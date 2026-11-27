# 研究定义

目标是从问题建模独立推到 iPG 的投影判据，能说明收敛条件，并用作者代码复查至少一个公开实验。

- 论文基准为 [arXiv v2 原文](../papers/GW-iPG-2605.04175v2.pdf)，2026-10-28 修订。公式、定理和表格沿用原文编号。
- 代码基准由 `examples/GWIPG` 的 Git 子模块固定。运行 `git submodule status` 查看提交。
- 研读范围包括平方损失 GWOT、Algorithm 1、附录 A–C 的证明主线，以及 §3 和附录 D–E 的实验读法。
- 实验记录保留命令、数据规模、种子、关键参数和实际输出。

见 [大纲](outline.md) 和 [复现记录](reproduction.md)。
