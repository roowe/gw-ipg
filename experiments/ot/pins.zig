const std = @import("std");

const Grid = extern struct { side: u32, rows: [*]const u32, cols: [*]const u32 };
const Options = extern struct { eta: f64, tolerance: f64, time_ms: u32, max_outer: u32 };
const Result = extern struct {
    outer_iterations: usize = 0,
    newton_steps: usize = 0,
    objective: f64 = 0,
    marginal_l1: f64 = 0,
    gap_bound: f64 = 0,
};

const Pixel = struct { x: i32, y: i32 };
const GridCost = struct { rows: []const Pixel, cols: []const Pixel, unit: f64 };

const Cost = union(enum) {
    dense: []const f64,
    grid: GridCost,

    fn row(cost: Cost, i: usize, n: usize) CostRow {
        return switch (cost) {
            .dense => |c| .{ .dense = c[i * n ..][0..n] },
            .grid => |g| .{ .grid = .{ .source = g.rows[i], .targets = g.cols, .unit = g.unit } },
        };
    }
};

const CostRow = union(enum) {
    dense: []const f64,
    grid: struct { source: Pixel, targets: []const Pixel, unit: f64 },

    inline fn at(row: CostRow, j: usize) f64 {
        return switch (row) {
            .dense => |c| c[j],
            .grid => |g| blk: {
                const target = g.targets[j];
                const dx = g.source.x - target.x;
                const dy = g.source.y - target.y;
                break :blk @as(f64, @floatFromInt(dx * dx + dy * dy)) * g.unit;
            },
        };
    }
};

const Evaluation = struct { objective: f64, mass: f64, residual: f64, largest: f64 };
const Edge = struct { i: u32, j: u32, weight: f64 };

const Problem = struct {
    a: []const f64,
    b: []const f64,
    cost: Cost,
    rounding_scale: f64,

    // For X^0=ab^T, absorbing the proximal dual updates gives
    // log X^k_ij = u_i + v_j - k C_ij / eta, with only two vectors of state.
    fn sinkhorn(p: Problem, potential: []f64, logs: []const f64, scale: f64, work: []f64) void {
        const m = p.a.len;
        const v = potential[m..];
        for (potential[0..m], logs[0..m], 0..) |*u, log_a, i| {
            const row = p.cost.row(i, v.len);
            var sum: f64 = 0;
            for (v, 0..) |value, j| sum += @exp(u.* + value - scale * row.at(j));
            if (sum > 0 and std.math.isFinite(sum)) {
                u.* += log_a - @log(sum);
            } else {
                var largest = -std.math.inf(f64);
                for (v, 0..) |value, j| largest = @max(largest, value - scale * row.at(j));
                sum = 0;
                for (v, 0..) |value, j| sum += @exp(value - scale * row.at(j) - largest);
                u.* = log_a - largest - @log(sum);
            }
        }
        @memset(work, 0);
        for (potential[0..m], 0..) |u, i| {
            const row = p.cost.row(i, v.len);
            for (v, work, 0..) |value, *sum, j| sum.* += @exp(u + value - scale * row.at(j));
        }
        for (v, work, logs[m..], 0..) |*value, sum, log_b, j| {
            if (sum > 0 and std.math.isFinite(sum)) {
                value.* += log_b - @log(sum);
            } else {
                var largest = -std.math.inf(f64);
                for (potential[0..m], 0..) |u, i| largest = @max(largest, u - scale * p.cost.row(i, v.len).at(j));
                var stable_sum: f64 = 0;
                for (potential[0..m], 0..) |u, i| stable_sum += @exp(u - scale * p.cost.row(i, v.len).at(j) - largest);
                value.* = log_b - largest - @log(stable_sum);
            }
        }
    }

    fn evaluate(p: Problem, potential: []const f64, scale: f64, sums: []f64) Evaluation {
        const m = p.a.len;
        @memset(sums, 0);
        var largest: f64 = 0;
        var objective: f64 = 0;
        for (potential[0..m], 0..) |u, i| {
            const row = p.cost.row(i, p.b.len);
            var row_sum: f64 = 0;
            for (potential[m..], sums[m..], 0..) |v, *col_sum, j| {
                const c = row.at(j);
                const flow = @exp(u + v - scale * c);
                row_sum += flow;
                col_sum.* += flow;
                objective += flow * c;
                largest = @max(largest, flow);
            }
            sums[i] = row_sum;
        }
        var row_error: f64 = 0;
        var col_error: f64 = 0;
        var mass: f64 = 0;
        for (sums[0..m], p.a) |actual, target| {
            mass += actual;
            row_error += @abs(actual - target);
        }
        for (sums[m..], p.b) |actual, target| col_error += @abs(actual - target);
        return .{ .objective = objective, .mass = mass, .residual = @max(row_error, col_error), .largest = largest };
    }

    // Freeze one side at a time and use the c-transform on the other side.
    // Both resulting pairs are feasible for the original linear OT dual.
    fn dualBound(p: Problem, recent: []const f64, average: []const f64, work: []f64) f64 {
        const m = p.a.len;
        const n = p.b.len;
        const col_recent = work[0..n];
        const col_average = work[n..];
        @memset(work, std.math.inf(f64));
        var row_recent: f64 = 0;
        var row_average: f64 = 0;
        for (p.a, recent[0..m], average[0..m], 0..) |mass, u_recent, u_average, i| {
            const row = p.cost.row(i, n);
            var best_recent = std.math.inf(f64);
            var best_average = std.math.inf(f64);
            for (recent[m..], average[m..], col_recent, col_average, 0..) |v_recent, v_average, *c_recent, *c_average, j| {
                const c = row.at(j);
                best_recent = @min(best_recent, c - v_recent);
                best_average = @min(best_average, c - v_average);
                c_recent.* = @min(c_recent.*, c - u_recent);
                c_average.* = @min(c_average.*, c - u_average);
            }
            row_recent += mass * best_recent;
            row_average += mass * best_average;
        }
        return @max(
            row_recent + dot(p.b, recent[m..]),
            row_average + dot(p.b, average[m..]),
            dot(p.a, recent[0..m]) + dot(p.b, col_recent),
            dot(p.a, average[0..m]) + dot(p.b, col_average),
        );
    }

    fn sparseHessian(p: Problem, allocator: std.mem.Allocator, edges: *std.ArrayList(Edge), potential: []const f64, scale: f64, eval: Evaluation) !void {
        const m = p.a.len;
        edges.clearRetainingCapacity();
        // Keep the full diagonal. Bound cross-term storage by 128(m+n).
        const edge_cap: f64 = @floatFromInt(128 * potential.len);
        const cutoff = @max(eval.largest * 1e-7, eval.mass / edge_cap);
        for (potential[0..m], 0..) |u, i| {
            const row = p.cost.row(i, p.b.len);
            for (potential[m..], 0..) |v, j| {
                const weight = @exp(u + v - scale * row.at(j));
                if (weight > cutoff) try edges.append(allocator, .{ .i = @intCast(i), .j = @intCast(m + j), .weight = weight });
            }
        }
    }
};

const Cg = struct {
    r: []f64,
    z: []f64,
    d: []f64,
    hd: []f64,

    fn solve(cg: Cg, edges: []const Edge, diagonal: []const f64, direction: []f64) void {
        @memset(direction, 0);
        // Fix one dual coordinate to remove the gauge freedom.
        const anchor = direction.len - 1;
        cg.r[anchor] = 0;
        for (cg.r, cg.z, diagonal) |r, *z, h| z.* = r / @max(h, 1e-300);
        @memcpy(cg.d, cg.z);
        var rz = dot(cg.r, cg.z);
        const target = rz * 1e-6;
        for (0..@min(anchor, 128)) |_| {
            for (cg.hd, diagonal, cg.d) |*out, h, d| out.* = h * d;
            for (edges) |edge| {
                cg.hd[edge.i] += edge.weight * cg.d[edge.j];
                cg.hd[edge.j] += edge.weight * cg.d[edge.i];
            }
            cg.hd[anchor] = 0;
            const curvature = dot(cg.d, cg.hd);
            if (!(curvature > 0 and std.math.isFinite(curvature))) break;
            const step = rz / curvature;
            for (direction, cg.d, cg.r, cg.hd) |*x, d, *r, hd| {
                x.* += step * d;
                r.* -= step * hd;
            }
            for (cg.r, cg.z, diagonal) |r, *z, h| z.* = r / @max(h, 1e-300);
            const next = dot(cg.r, cg.z);
            if (!(next > target)) break;
            const beta = next / rz;
            rz = next;
            for (cg.d, cg.z) |*d, z| d.* = z + beta * d.*;
        }
    }
};

fn square(x: f64) f64 {
    return x * x;
}

fn dot(u: []const f64, v: []const f64) f64 {
    var value: f64 = 0;
    for (u, v) |x, y| value += x * y;
    return value;
}

fn now() i64 {
    var value: std.c.timespec = undefined;
    if (std.c.clock_gettime(.MONOTONIC, &value) != 0) unreachable;
    return value.sec * std.time.ns_per_s + value.nsec;
}

fn validMarginal(marginal: []const f64) bool {
    var sum: f64 = 0;
    for (marginal) |weight| {
        if (!(weight > 0 and std.math.isFinite(weight))) return false;
        sum += weight;
    }
    return @abs(sum - 1) <= 1e-12;
}

fn solve(allocator: std.mem.Allocator, a: []const f64, b: []const f64, cost: Cost, output: ?[]f64, opts: Options, result: *Result) !void {
    result.* = .{};
    const m = a.len;
    const n = b.len;
    const dim = m + n;
    if (m == 0 or n == 0 or dim > std.math.maxInt(u32) or !validMarginal(a) or !validMarginal(b) or
        !(opts.eta > 0 and std.math.isFinite(opts.eta)) or
        !(opts.tolerance > 0 and std.math.isFinite(opts.tolerance)) or
        opts.time_ms == 0 or opts.max_outer == 0) return error.InvalidInput;
    const deadline = now() + @as(i64, opts.time_ms) * std.time.ns_per_ms;
    const rounding_scale = switch (cost) {
        .dense => |values| blk: {
            var lo = std.math.inf(f64);
            var hi = -std.math.inf(f64);
            for (values) |value| {
                if (!std.math.isFinite(value)) return error.InvalidInput;
                lo = @min(lo, value);
                hi = @max(hi, value);
            }
            // For the shifted nonnegative cost, at most the combined
            // marginal error is added by rounding. Account for the shift
            // as well when the approximate coupling has mass other than 1.
            break :blk 2 * (hi - lo) + @abs(lo);
        },
        .grid => 2,
    };
    if (!std.math.isFinite(rounding_scale) or !std.math.isFinite(@as(f64, @floatFromInt(opts.max_outer)) / opts.eta)) return error.InvalidInput;
    const p = Problem{ .a = a, .b = b, .cost = cost, .rounding_scale = rounding_scale };
    const storage = try allocator.alloc(f64, 11 * dim + 2 * n);
    defer allocator.free(storage);
    const logs = storage[0..dim];
    const potential = storage[dim..][0..dim];
    const accepted = storage[2 * dim ..][0..dim];
    const warm = storage[3 * dim ..][0..dim];
    const sums = storage[4 * dim ..][0..dim];
    const trial = storage[5 * dim ..][0..dim];
    const direction = storage[6 * dim ..][0..dim];
    const cg = Cg{
        .r = storage[7 * dim ..][0..dim],
        .z = storage[8 * dim ..][0..dim],
        .d = storage[9 * dim ..][0..dim],
        .hd = storage[10 * dim ..][0..dim],
    };
    const work = storage[11 * dim ..];
    for (a, logs[0..m]) |mass, *value| value.* = @log(mass);
    for (b, logs[m..]) |mass, *value| value.* = @log(mass);
    @memcpy(accepted, logs);
    @memset(warm, 0);

    var edges: std.ArrayList(Edge) = .empty;
    defer edges.deinit(allocator);
    const inner_target = opts.tolerance / (8 * @max(2, rounding_scale));
    var best_dual = -std.math.inf(f64);
    defer if (output) |plan| {
        if (result.outer_iterations > 0) {
            const scale = @as(f64, @floatFromInt(result.outer_iterations)) / opts.eta;
            for (accepted[0..m], 0..) |u, i| {
                const row = cost.row(i, n);
                for (accepted[m..], plan[i * n ..][0..n], 0..) |v, *flow, j| {
                    flow.* = @exp(u + v - scale * row.at(j));
                }
            }
        }
    };

    for (1..@as(usize, opts.max_outer) + 1) |outer| {
        const scale = @as(f64, @floatFromInt(outer)) / opts.eta;
        const inner_tol = @max(2e-12, inner_target / @sqrt(@as(f64, @floatFromInt(outer))));
        for (potential, accepted, warm) |*value, previous, delta| value.* = previous + delta;
        for (0..3) |_| {
            if (now() >= deadline) return error.TimeLimit;
            p.sinkhorn(potential, logs, scale, work[0..n]);
        }
        var eval = p.evaluate(potential, scale, sums);
        for (0..60) |_| {
            if (eval.residual <= inner_tol) break;
            if (now() >= deadline) return error.TimeLimit;
            if (!std.math.isFinite(eval.residual)) return error.NumericalFailure;

            try p.sparseHessian(allocator, &edges, potential, scale, eval);
            for (a, sums[0..m], cg.r[0..m]) |target, actual, *r| r.* = target - actual;
            for (b, sums[m..], cg.r[m..]) |target, actual, *r| r.* = target - actual;
            @memcpy(trial, cg.r);
            cg.solve(edges.items, sums, direction);
            const ascent = dot(trial, direction);
            const linear = dot(a, direction[0..m]) + dot(b, direction[m..]);
            var step: f64 = 1;
            var moved = false;
            if (ascent > 0 and std.math.isFinite(ascent)) {
                for (0..12) |_| {
                    if (now() >= deadline) return error.TimeLimit;
                    for (trial, potential, direction) |*value, current, d| value.* = current + step * d;
                    const next = p.evaluate(trial, scale, sums);
                    const gain = step * linear - (next.mass - eval.mass);
                    if (std.math.isFinite(next.residual) and
                        (gain >= 1e-4 * step * ascent or
                            (gain >= -1e-12 and next.residual < 0.8 * eval.residual)))
                    {
                        @memcpy(potential, trial);
                        eval = next;
                        result.newton_steps += 1;
                        moved = true;
                        break;
                    }
                    step *= 0.5;
                }
            }
            if (!moved) {
                p.sinkhorn(potential, logs, scale, work[0..n]);
                eval = p.evaluate(potential, scale, sums);
            }
        }
        for (trial, potential, accepted) |*v, current, previous| v.* = (current - previous) * opts.eta;
        for (direction, potential, logs) |*v, current, initial| v.* = (current - initial) / scale;
        best_dual = @max(best_dual, p.dualBound(trial, direction, work));
        const gap = @max(eval.objective - best_dual + p.rounding_scale * eval.residual, 0);
        if (!std.math.isFinite(gap) or !std.math.isFinite(eval.objective) or
            !std.math.isFinite(eval.residual)) return error.NumericalFailure;
        for (warm, potential, accepted) |*delta, value, previous| delta.* = value - previous;
        @memcpy(accepted, potential);
        result.outer_iterations = outer;
        result.objective = eval.objective;
        result.marginal_l1 = eval.residual;
        result.gap_bound = gap;
        if (eval.residual <= opts.tolerance and gap <= opts.tolerance) return;
    }
    return error.IterationLimit;
}

fn solveGrid(allocator: std.mem.Allocator, a: []const f64, b: []const f64, grid: Grid, output: ?[]f64, opts: Options, result: *Result) !void {
    if (grid.side < 2 or grid.side > 32768) return error.InvalidInput;
    const coords = try allocator.alloc(Pixel, a.len + b.len);
    defer allocator.free(coords);
    for ([_][]const u32{ grid.rows[0..a.len], grid.cols[0..b.len] }, [_]usize{ 0, a.len }) |indices, offset| {
        for (indices, coords[offset..][0..indices.len]) |index, *pixel| {
            if (index >= grid.side * grid.side) return error.InvalidInput;
            pixel.* = .{ .x = @intCast(index / grid.side), .y = @intCast(index % grid.side) };
        }
    }
    const cost = Cost{ .grid = .{
        .rows = coords[0..a.len],
        .cols = coords[a.len..],
        .unit = 0.5 / square(@floatFromInt(grid.side - 1)),
    } };
    return solve(allocator, a, b, cost, output, opts, result);
}

export fn ot_pins(
    rows: usize,
    cols: usize,
    a: [*]const f64,
    b: [*]const f64,
    costs: ?[*]const f64,
    grid: ?*const Grid,
    plan: ?[*]f64,
    options: *const Options,
    result: *Result,
) c_int {
    result.* = .{};
    const cells = std.math.mul(usize, rows, cols) catch return 4;
    if ((costs == null) == (grid == null)) return 4;
    const allocator = std.heap.page_allocator;
    const output = if (plan) |data| data[0..cells] else null;
    const solved = if (costs) |data|
        solve(allocator, a[0..rows], b[0..cols], .{ .dense = data[0..cells] }, output, options.*, result)
    else
        solveGrid(allocator, a[0..rows], b[0..cols], grid.?.*, output, options.*, result);
    solved catch |err| return switch (err) {
        error.TimeLimit => 1,
        error.OutOfMemory => 3,
        error.InvalidInput => 4,
        error.IterationLimit => 5,
        error.NumericalFailure => 6,
    };
    return 0;
}

test "PINS solves rectangular OT with signed costs" {
    const a = [_]f64{ 0.4, 0.6 };
    const b = [_]f64{ 0.1, 0.2, 0.7 };
    const cost = Cost{ .dense = &.{ -1, 2, 0, 1, -2, 0 } };
    const opts = Options{ .eta = 0.05, .tolerance = 5e-8, .time_ms = 3000, .max_outer = 300 };
    var plan: [6]f64 = undefined;
    var result: Result = undefined;
    try solve(std.testing.allocator, &a, &b, cost, &plan, opts, &result);
    for (plan, [_]f64{ 0.1, 0, 0.3, 0, 0.2, 0.4 }) |actual, expected| {
        try std.testing.expectApproxEqAbs(expected, actual, opts.tolerance);
    }
    try std.testing.expect(result.newton_steps > 0);
}

test "implicit grid and dense cost agree" {
    const a = [_]f64{ 0.4, 0.6 };
    const b = [_]f64{ 0.7, 0.3 };
    const opts = Options{ .eta = 0.05, .tolerance = 5e-8, .time_ms = 3000, .max_outer = 300 };
    const dense = Cost{ .dense = &.{ 0.5, 1, 0, 0.5 } };
    const grid = Grid{ .side = 2, .rows = &.{ 0, 1 }, .cols = &.{ 1, 3 } };
    var dense_result: Result = undefined;
    var grid_result: Result = undefined;
    try solve(std.testing.allocator, &a, &b, dense, null, opts, &dense_result);
    try solveGrid(std.testing.allocator, &a, &b, grid, null, opts, &grid_result);
    try std.testing.expectApproxEqAbs(@as(f64, 0.35), grid_result.objective, opts.tolerance);
    try std.testing.expectEqual(dense_result.objective, grid_result.objective);
}

test "iteration limit reports the last completed proximal iterate" {
    const a = [_]f64{ 0.5, 0.5 };
    const opts = Options{ .eta = 1, .tolerance = 5e-8, .time_ms = 3000, .max_outer = 1 };
    const costs = [_]f64{ 0, 1, 1, 0 };
    var plan: [4]f64 = undefined;
    var result: Result = undefined;
    try std.testing.expectError(error.IterationLimit, solve(
        std.testing.allocator,
        &a,
        &a,
        .{ .dense = &costs },
        &plan,
        opts,
        &result,
    ));
    try std.testing.expectEqual(@as(usize, 1), result.outer_iterations);
    try std.testing.expectApproxEqAbs(dot(&plan, &costs), result.objective, 1e-14);
    try std.testing.expect(result.gap_bound > opts.tolerance);
}
