const std = @import("std");

pub const Options = struct {
    lambda: f64 = 0,
    tolerance: f64 = 5e-8,
    max_outer: usize = 150,
    max_newton: usize = 300,
    time_ms: u32 = 3000,
};

pub const Result = extern struct {
    outer_iterations: usize,
    newton_steps: usize,
    primal_dual_gap: f64,
};

const tau: f64 = 5;
const rho: f64 = 0.99;
const Edge = struct { row: u32, col: u32 };

const Problem = struct {
    a: []const f64,
    b: []const f64,
    costs: []const f64,
    lambda: f64,

    fn dimension(p: Problem) usize {
        return p.a.len + p.b.len;
    }

    fn initializeCandidate(p: Problem, plan: []const f64, y: []const f64, sigma: f64, z: []f64) void {
        for (y[0..p.a.len], 0..) |u, i| {
            const offset = i * p.b.len;
            for (y[p.a.len..], 0..) |v, j| {
                const index = offset + j;
                z[index] = plan[index] + sigma * (u + v - p.costs[index]);
            }
        }
    }

    fn evaluate(p: Problem, plan: []const f64, shift: []const f64, sigma: f64, z: []const f64, gradient: []f64) Evaluation {
        const inverse_scale = p.inverseScale(sigma);
        for (p.a, gradient[0..p.a.len]) |mass, *g| g.* = -mass;
        for (p.b, gradient[p.a.len..]) |mass, *g| g.* = -mass;
        var plan_step_sq: f64 = 0;
        for (p.a, 0..) |_, i| {
            const offset = i * p.b.len;
            for (p.b, p.a.len..) |_, j| {
                const index = offset + j - p.a.len;
                const positive = @max(z[index], 0) * inverse_scale;
                gradient[i] += positive;
                gradient[j] += positive;
                plan_step_sq += squared(positive - plan[index]);
            }
        }
        const feasibility = @max(l1(gradient[0..p.a.len]), l1(gradient[p.a.len..]));
        var dual_step_sq: f64 = 0;
        for (gradient, shift) |*g, delta| {
            dual_step_sq += squared(delta);
            g.* += (tau / sigma) * delta;
        }
        return .{
            .feasibility = feasibility,
            .step_sq = plan_step_sq + tau * dual_step_sq,
        };
    }

    fn jacobian(p: Problem, z: []const f64, sigma: f64, storage: []Edge, diagonal: []f64) Jacobian {
        const proximal = tau / sigma;
        const weight = sigma * p.inverseScale(sigma);
        @memset(diagonal, proximal);
        var count: usize = 0;
        for (p.a, 0..) |_, i| {
            const offset = i * p.b.len;
            for (z[offset..][0..p.b.len], p.a.len..) |value, j| {
                if (value <= 0) continue;
                storage[count] = .{ .row = @intCast(i), .col = @intCast(j) };
                count += 1;
                diagonal[i] += weight;
                diagonal[j] += weight;
            }
        }
        return .{ .active = storage[0..count], .proximal = proximal, .weight = weight };
    }

    fn inverseScale(p: Problem, sigma: f64) f64 {
        return 1 / (1 + p.lambda * sigma);
    }

    fn gap(p: Problem, y: []const f64, plan: []const f64) f64 {
        var primal: f64 = 0;
        var dual = dot(p.b, y[p.a.len..]);
        var penalty_sq: f64 = 0;
        for (p.a, 0..) |mass, i| {
            var excess: f64 = 0;
            const offset = i * p.b.len;
            for (p.costs[offset..][0..p.b.len], plan[offset..][0..p.b.len], y[p.a.len..]) |cost, flow, v| {
                const slack = @max(y[i] + v - cost, 0);
                excess = @max(excess, slack);
                penalty_sq += squared(slack);
                primal += flow * cost + (p.lambda / 2) * squared(flow);
            }
            // Linear OT requires feasible dual potentials; QROT penalizes violations.
            dual += mass * (y[i] - if (p.lambda == 0) excess else 0);
        }
        if (p.lambda > 0) dual -= penalty_sq / p.lambda / 2;
        return @abs(primal - dual);
    }
};

const Evaluation = struct {
    feasibility: f64,
    step_sq: f64,

    fn accepts(evaluation: Evaluation, gradient: []const f64, y: []const f64, shift: []const f64, w: []const f64, sigma: f64) bool {
        var inner: f64 = 0;
        var error_sq: f64 = 0;
        for (gradient, y, shift, w) |g, current, delta, auxiliary| {
            inner += (auxiliary - current - delta) * (sigma * g);
            error_sq += squared(sigma * g);
        }
        return 2 * @abs(inner) + error_sq <= rho * evaluation.step_sq;
    }
};

const Jacobian = struct {
    active: []const Edge,
    proximal: f64,
    weight: f64,

    fn multiply(h: Jacobian, vector: []const f64, product: []f64) void {
        for (product, vector) |*out, value| out.* = h.proximal * value;
        for (h.active) |edge| {
            const update = h.weight * (vector[edge.row] + vector[edge.col]);
            product[edge.row] += update;
            product[edge.col] += update;
        }
    }
};

const Cg = struct {
    residual: []f64,
    preconditioned: []f64,
    search: []f64,
    product: []f64,

    fn direction(cg: Cg, h: Jacobian, diagonal: []const f64, gradient: []const f64, out: []f64, deadline: i64) !void {
        const initial_norm = @sqrt(dot(gradient, gradient));
        // Algorithm 2 with exponent mu = 1/2, tightened to ensure descent.
        const tolerance = @min(0.1, initial_norm * @min(0.1, @sqrt(initial_norm)));
        @memset(out, 0);
        for (gradient, cg.residual, cg.preconditioned, cg.search, diagonal) |g, *r, *s, *p, d| {
            r.* = -g;
            s.* = r.* / d;
            p.* = s.*;
        }
        var scale = dot(cg.residual, cg.preconditioned);
        for (0..(2 * gradient.len)) |iteration| {
            if (iteration % 16 == 0 and now() >= deadline) return error.TimeLimit;
            h.multiply(cg.search, cg.product);
            const step = scale / dot(cg.search, cg.product);
            if (!std.math.isFinite(step)) return error.NumericalFailure;
            for (out, cg.search, cg.residual, cg.product) |*x, p, *r, hp| {
                x.* += step * p;
                r.* -= step * hp;
            }
            if (dot(cg.residual, cg.residual) <= squared(tolerance)) {
                h.multiply(out, cg.product);
                for (cg.residual, gradient, cg.product) |*r, g, hd| r.* = -g - hd;
                if (dot(cg.residual, cg.residual) <= squared(tolerance)) return;
                for (cg.preconditioned, cg.residual, diagonal) |*s, r, d| s.* = r / d;
                @memcpy(cg.search, cg.preconditioned);
                scale = dot(cg.residual, cg.preconditioned);
                continue;
            }
            for (cg.preconditioned, cg.residual, diagonal) |*s, r, d| s.* = r / d;
            const new_scale = dot(cg.residual, cg.preconditioned);
            for (cg.search, cg.preconditioned) |*p, s| p.* = s + (new_scale / scale) * p.*;
            scale = new_scale;
        }
        return error.IterationLimit;
    }
};

fn lineSearch(p: Problem, z: []f64, displacement: []f64, direction: []const f64, gradient: []const f64, sigma: f64, deadline: i64) !void {
    const derivative = dot(gradient, direction);
    if (derivative >= 0) return error.NumericalFailure;
    const norm_sq = dot(direction, direction);
    const inverse_scale = p.inverseScale(sigma);
    var alpha: f64 = 1;
    for (0..60) |_| {
        if (now() >= deadline) return error.TimeLimit;
        const shift = sigma * alpha;
        var remainder = tau * squared(alpha) * norm_sq;
        for (direction[0..p.a.len], 0..) |du, i| {
            const offset = i * p.b.len;
            for (z[offset..][0..p.b.len], direction[p.a.len..]) |value, dv| {
                const change = shift * (du + dv);
                const trial = value + change;
                // Remove the first-order term before summing to avoid cancellation.
                const hinge_remainder = if (value > 0)
                    if (trial > 0) squared(change) else -value * (value + 2 * change)
                else
                    squared(@max(trial, 0));
                remainder += inverse_scale * hinge_remainder;
            }
        }
        if (remainder <= -2 * sigma * 0.9 * alpha * derivative) {
            // Keep the affine argument current in the inner loop so small
            // Newton corrections survive rounding around the absolute potentials.
            for (displacement, direction) |*current, d| current.* += alpha * d;
            for (direction[0..p.a.len], 0..) |du, i| {
                for (z[i * p.b.len ..][0..p.b.len], direction[p.a.len..]) |*value, dv| {
                    value.* += shift * (du + dv);
                }
            }
            return;
        }
        alpha *= 0.5;
    }
    return error.NumericalFailure;
}

/// ripALM Algorithm 1 for linear or quadratically regularized OT, initialized at zero.
pub fn solve(
    allocator: std.mem.Allocator,
    a: []const f64,
    b: []const f64,
    costs: []const f64,
    plan: []f64,
    options: Options,
) !Result {
    const cells = std.math.mul(usize, a.len, b.len) catch return error.InvalidInput;
    const p: Problem = .{ .a = a, .b = b, .costs = costs, .lambda = options.lambda };
    if (cells == 0 or cells != costs.len or cells != plan.len or
        p.dimension() > std.math.maxInt(u32) or options.time_ms == 0 or
        !(options.tolerance > 0 and std.math.isFinite(options.tolerance)) or
        !(options.lambda >= 0 and options.lambda <= std.math.floatMax(f64) / 1e4))
        return error.InvalidInput;
    const mass_a = try totalMass(a);
    const mass_b = try totalMass(b);
    if (@abs(mass_a - mass_b) > 1e-12 * @max(mass_a, mass_b)) return error.InvalidInput;
    for (costs) |cost| {
        if (!std.math.isFinite(cost)) return error.InvalidInput;
    }
    const deadline = now() + @as(i64, options.time_ms) * std.time.ns_per_ms;
    const dim = p.dimension();
    const vectors = try allocator.alloc(f64, dim * 10);
    defer allocator.free(vectors);
    const z = try allocator.alloc(f64, cells);
    defer allocator.free(z);
    const active = try allocator.alloc(Edge, cells);
    defer allocator.free(active);

    const y = vectors[0..dim];
    const shift = vectors[dim..][0..dim];
    const w = vectors[2 * dim ..][0..dim];
    const gradient = vectors[3 * dim ..][0..dim];
    const direction = vectors[4 * dim ..][0..dim];
    const diagonal = vectors[5 * dim ..][0..dim];
    const cg: Cg = .{
        .residual = vectors[6 * dim ..][0..dim],
        .preconditioned = vectors[7 * dim ..][0..dim],
        .search = vectors[8 * dim ..][0..dim],
        .product = vectors[9 * dim ..][0..dim],
    };
    @memset(y, 0);
    @memset(w, 0);
    @memset(plan, 0);
    var sigma: f64 = 1;
    var steps: usize = 0;

    for (1..options.max_outer + 1) |outer| {
        @memset(shift, 0);
        p.initializeCandidate(plan, y, sigma, z);
        for (0..options.max_newton + 1) |inner| {
            if (now() >= deadline) return error.TimeLimit;
            const check = p.evaluate(plan, shift, sigma, z, gradient);
            if (check.accepts(gradient, y, shift, w, sigma)) {
                const inverse_scale = p.inverseScale(sigma);
                for (plan, z) |*entry, value| entry.* = @max(value, 0) * inverse_scale;
                for (y, shift) |*current, delta| current.* += delta;
                for (w, gradient) |*auxiliary, g| auxiliary.* -= sigma * g;
                if (check.feasibility <= options.tolerance) {
                    const gap = p.gap(y, plan);
                    if (gap <= options.tolerance)
                        return .{ .outer_iterations = outer, .newton_steps = steps, .primal_dual_gap = gap };
                }
                break;
            }
            if (inner == options.max_newton) return error.IterationLimit;
            const h = p.jacobian(z, sigma, active, diagonal);
            try cg.direction(h, diagonal, gradient, direction, deadline);
            try lineSearch(p, z, shift, direction, gradient, sigma, deadline);
            steps += 1;
        }
        sigma = @min(1e4, sigma * 1.5);
    }
    return error.IterationLimit;
}

fn squared(value: f64) f64 {
    return value * value;
}

fn dot(left: []const f64, right: []const f64) f64 {
    var result: f64 = 0;
    for (left, right) |x, y| result += x * y;
    return result;
}

fn l1(vector: []const f64) f64 {
    var result: f64 = 0;
    for (vector) |value| result += @abs(value);
    return result;
}

fn totalMass(marginal: []const f64) !f64 {
    var total: f64 = 0;
    for (marginal) |weight| {
        if (!std.math.isFinite(weight) or weight < 0) return error.InvalidInput;
        total += weight;
    }
    if (!std.math.isFinite(total) or total <= 0) return error.InvalidInput;
    return total;
}

fn now() i64 {
    var value: std.c.timespec = undefined;
    if (std.c.clock_gettime(.MONOTONIC, &value) != 0) unreachable;
    return value.sec * std.time.ns_per_s + value.nsec;
}

export fn ot_lp(
    rows: usize,
    cols: usize,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    milliseconds: c_int,
) c_int {
    var result: Result = undefined;
    return ot_ripalm(rows, cols, a, b, costs, plan, milliseconds, 0, &result);
}

export fn ot_ripalm(
    rows: usize,
    cols: usize,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    milliseconds: c_int,
    lambda: f64,
    result: *Result,
) c_int {
    if (milliseconds <= 0) return 4;
    const cells = std.math.mul(usize, rows, cols) catch return 4;
    result.* = solve(std.heap.page_allocator, a[0..rows], b[0..cols], costs[0..cells], plan[0..cells], .{
        .time_ms = @intCast(milliseconds),
        .lambda = lambda,
    }) catch |err| return switch (err) {
        error.TimeLimit => 1,
        error.NumericalFailure => 6,
        error.OutOfMemory => 3,
        error.InvalidInput => 4,
        error.IterationLimit => 5,
    };
    return 0;
}

test "quadratic regularization changes the optimizer of a two by two transport" {
    var plan: [4]f64 = undefined;
    const a: []const f64 = &.{ 0.5, 0.5 };
    const costs: []const f64 = &.{ 0, 0.25, 0.25, 0 };
    const result = try solve(std.testing.allocator, a, a, costs, &plan, .{ .lambda = 1 });
    try std.testing.expect(result.primal_dual_gap <= 5e-8);
    for (plan, [4]f64{ 0.375, 0.125, 0.125, 0.375 }) |actual, expected| {
        try std.testing.expectApproxEqAbs(expected, actual, 5e-8);
    }
}

test "solve rectangular OT with a zero marginal and signed costs" {
    var plan: [6]f64 = undefined;
    const result = try solve(
        std.testing.allocator,
        &.{ 0.25, 0.75 },
        &.{ 0.5, 0, 0.5 },
        &.{ -2, -100, 4, 3, -100, 1 },
        &plan,
        .{},
    );
    try std.testing.expect(result.newton_steps > 0);
    for (plan, [6]f64{ 0.25, 0, 0, 0.25, 0, 0.5 }) |actual, expected| {
        try std.testing.expectApproxEqAbs(expected, actual, 5e-8);
    }
}

test "stop without claiming convergence at the outer iteration limit" {
    var plan: [4]f64 = undefined;
    try std.testing.expectError(error.IterationLimit, solve(
        std.testing.allocator,
        &.{ 0.5, 0.5 },
        &.{ 0.5, 0.5 },
        &.{ 1, 2, 2, 10 },
        &plan,
        .{ .max_outer = 1 },
    ));
}
