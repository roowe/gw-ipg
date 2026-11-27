const std = @import("std");

extern fn gwipg_pot_emd(
    n: c_int,
    m: c_int,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    alpha: [*]f64,
    beta: [*]f64,
    value: *f64,
    max_iterations: u64,
) c_int;

/// Solve balanced, dense OT. Costs and output are row-major and must not alias.
/// On error the plan may contain a partial solution.
pub fn solve(
    allocator: std.mem.Allocator,
    a: []const f64,
    b: []const f64,
    costs: []const f64,
    plan: []f64,
    max_iterations: u64,
) !f64 {
    if (a.len == 0 or b.len == 0 or a.len >= std.math.maxInt(c_int) or
        b.len >= std.math.maxInt(c_int) - a.len or max_iterations == 0)
        return error.InvalidInput;
    const cells = std.math.mul(usize, a.len, b.len) catch return error.InvalidInput;
    if (costs.len != cells or plan.len != cells) return error.InvalidInput;

    const source_mass = try totalMass(a);
    const target_mass = try totalMass(b);
    if (@abs(source_mass - target_mass) > 1e-12 * @max(source_mass, target_mass))
        return error.UnbalancedMass;
    for (costs) |value| {
        if (!std.math.isFinite(value)) return error.InvalidInput;
    }

    const dual = try allocator.alloc(f64, a.len + b.len);
    defer allocator.free(dual);
    @memset(plan, 0);
    var value: f64 = 0;
    return switch (gwipg_pot_emd(
        @intCast(a.len),
        @intCast(b.len),
        a.ptr,
        b.ptr,
        costs.ptr,
        plan.ptr,
        dual.ptr,
        dual[a.len..].ptr,
        &value,
        max_iterations,
    )) {
        1 => value,
        0 => error.Infeasible,
        2 => error.Unbounded,
        3 => error.IterationLimit,
        -1 => error.OutOfMemory,
        else => unreachable,
    };
}

fn totalMass(weights: []const f64) !f64 {
    var total: f64 = 0;
    for (weights) |mass| {
        if (!std.math.isFinite(mass) or mass < 0) return error.InvalidInput;
        total += mass;
    }
    if (!std.math.isFinite(total) or total <= 0) return error.InvalidInput;
    return total;
}

// C ABI for the experiment driver. A nonzero status means the plan is unusable.
export fn ot_emd(
    n: usize,
    m: usize,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    value: *f64,
    max_iterations: u64,
) c_int {
    const cells = std.math.mul(usize, n, m) catch return 1;
    value.* = solve(std.heap.page_allocator, a[0..n], b[0..m], costs[0..cells], plan[0..cells], max_iterations) catch |err| return switch (err) {
        error.InvalidInput => 1,
        error.UnbalancedMass => 2,
        error.Infeasible => 3,
        error.Unbounded => 4,
        error.IterationLimit => 5,
        error.OutOfMemory => 6,
    };
    return 0;
}

test "rectangular OT with a zero marginal and signed costs" {
    var plan = [_]f64{ 10, 10, 10, 10, 10, 10 };
    const value = try solve(
        std.testing.allocator,
        &.{ 0.25, 0.75 },
        &.{ 0.5, 0, 0.5 },
        &.{ -2, -100, 4, 3, -100, 1 },
        &plan,
        1000,
    );
    try std.testing.expectApproxEqAbs(0.75, value, 1e-14);
    try std.testing.expectEqualSlices(f64, &.{ 0.25, 0, 0, 0.25, 0, 0.5 }, &plan);
}

test "unequal marginals fail before calling POT" {
    var plan: [1]f64 = undefined;
    try std.testing.expectError(error.UnbalancedMass, solve(
        std.testing.allocator,
        &.{1},
        &.{0.5},
        &.{0},
        &plan,
        1000,
    ));
}
