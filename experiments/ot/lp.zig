const std = @import("std");

extern fn gwipg_solve_lp(
    rows: c_int,
    cols: c_int,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    milliseconds: c_int,
) c_int;

/// Balanced transport, row-major costs and plan. Only status 0 supplies a plan.
export fn ot_lp(
    rows: usize,
    cols: usize,
    a: [*]const f64,
    b: [*]const f64,
    costs: [*]const f64,
    plan: [*]f64,
    milliseconds: c_int,
) c_int {
    const max_cells = (std.math.maxInt(c_int) - 1) / 2;
    if (rows == 0 or cols == 0 or rows > max_cells / cols or milliseconds <= 0) return 4;
    return gwipg_solve_lp(@intCast(rows), @intCast(cols), a, b, costs, plan, milliseconds);
}

test "rectangular balanced transport with a zero marginal and signed costs" {
    const a = [_]f64{ 0.25, 0.75 };
    const b = [_]f64{ 0.5, 0, 0.5 };
    const costs = [_]f64{ -2, -100, 4, 3, -100, 1 };
    var plan: [6]f64 = undefined;
    try std.testing.expectEqual(@as(c_int, 0), ot_lp(a.len, b.len, &a, &b, &costs, &plan, 1000));
    for (plan, [6]f64{ 0.25, 0, 0, 0.25, 0, 0.5 }) |actual, expected| {
        try std.testing.expectApproxEqAbs(expected, actual, 1e-10);
    }
}
