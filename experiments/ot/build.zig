const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const module = b.createModule(.{
        .root_source_file = b.path("emd.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    module.addCSourceFiles(.{
        .files = &.{ "emd_bridge.cpp", "vendor/pot/EMD_wrapper.cpp" },
    });

    const library = b.addLibrary(.{ .name = "gwipg_emd", .root_module = module, .linkage = .dynamic });
    b.installArtifact(library);

    const tests = b.step("test", "Test the OT and enabled LP solvers");
    tests.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = module })).step);

    const ripalm = b.createModule(.{
        .root_source_file = b.path("ripalm.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    b.installArtifact(b.addLibrary(.{ .name = "gwipg_ripalm", .root_module = ripalm, .linkage = .dynamic }));
    tests.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = ripalm })).step);

    const pins = b.createModule(.{
        .root_source_file = b.path("pins.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    b.installArtifact(b.addLibrary(.{ .name = "gwipg_pins", .root_module = pins, .linkage = .dynamic }));
    tests.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = pins })).step);

    const backends = .{
        .{ "highs", "highs" },
        .{ "clp", "Clp" },
        .{ "glpk", "glpk" },
        .{ "glop", "ortools" },
    };
    const coinutils_prefix = b.option([]const u8, "coinutils-prefix", "Install prefix for CoinUtils (defaults to Clp's prefix)");
    inline for (backends) |backend| {
        const name, const lib_name = backend;
        if (b.option([]const u8, name ++ "-prefix", "Install prefix for " ++ name)) |prefix| {
            const lp = b.createModule(.{
                .root_source_file = b.path("lp.zig"),
                .target = target,
                .optimize = optimize,
                .link_libcpp = true,
            });
            lp.addCSourceFiles(.{
                .files = &.{"lp/" ++ name ++ ".cpp"},
                .flags = if (comptime std.mem.eql(u8, name, "glop"))
                    &.{ "-std=c++20", "-DOR_PROTO_DLL=", "-DPROTOBUF_USE_DLLS", "-Wno-deprecated-declarations" }
                else
                    &.{"-std=c++20"},
            });
            lp.addIncludePath(.{ .cwd_relative = b.pathJoin(&.{ prefix, "include" }) });
            if (comptime std.mem.eql(u8, name, "highs")) {
                lp.addIncludePath(.{ .cwd_relative = b.pathJoin(&.{ prefix, "include", "highs" }) });
            }
            if (comptime std.mem.eql(u8, name, "clp")) {
                lp.addIncludePath(.{ .cwd_relative = b.pathJoin(&.{ prefix, "include", "clp", "coin" }) });
                const coin = coinutils_prefix orelse prefix;
                lp.addIncludePath(.{ .cwd_relative = b.pathJoin(&.{ coin, "include", "coinutils", "coin" }) });
                lp.addIncludePath(.{ .cwd_relative = b.pathJoin(&.{ coin, "include", "coin" }) });
            }
            const lib_dir: std.Build.LazyPath = .{ .cwd_relative = b.pathJoin(&.{ prefix, "lib" }) };
            lp.addLibraryPath(lib_dir);
            lp.addRPath(lib_dir);
            lp.linkSystemLibrary(lib_name, .{ .use_pkg_config = .no });
            b.installArtifact(b.addLibrary(.{
                .name = "gwipg_" ++ name,
                .root_module = lp,
                .linkage = .dynamic,
            }));
            tests.dependOn(&b.addRunArtifact(b.addTest(.{ .root_module = lp })).step);
        }
    }
}
