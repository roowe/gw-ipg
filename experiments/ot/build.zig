const std = @import("std");

pub fn build(b: *std.Build) void {
    const module = b.createModule(.{
        .root_source_file = b.path("emd.zig"),
        .target = b.standardTargetOptions(.{}),
        .optimize = b.standardOptimizeOption(.{}),
        .link_libcpp = true,
    });
    module.addCSourceFiles(.{
        .files = &.{ "emd_bridge.cpp", "vendor/pot/EMD_wrapper.cpp" },
    });

    const library = b.addLibrary(.{ .name = "gwipg_emd", .root_module = module, .linkage = .dynamic });
    b.installArtifact(library);

    const tests = b.addTest(.{ .root_module = module });
    b.step("test", "Test the native POT EMD integration").dependOn(&b.addRunArtifact(tests).step);
}
