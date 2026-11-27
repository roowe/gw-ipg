# GW 与 OT 论文

## GW-iPG

GW-iPG 求解平方损失下的非凸 Gromov–Wasserstein 问题，用两个空间各自的内部距离来寻找耦合。每轮先沿 GW 梯度更新，再把结果投影到满足边际约束的耦合集合。论文用可计算的边际残差控制近似投影的精度，并给出收敛到驻点的条件。

- **论文** [GW-iPG v2](GW-iPG-2605.04175v2.pdf)
- **作者代码** [GW 外层迭代](../examples/GWIPG/src/gwipg/solver.py) · [内层投影](../examples/GWIPG/src/gwipg/projection.py)
- **实验** [作者归档结果](../examples/GWIPG/paper_results/README.md) · [本地复现记录](../book/reproduction.md)

## ripALM

ripALM 用带相对误差判据的近端增广拉格朗日法求解线性约束凸优化问题。本地 Zig 版覆盖线性 OT（λ = 0）和二次正则 OT（λ > 0）。前者对应 GW 的 Frank–Wolfe 线性子问题，后者可以表达 GW-iPG 的欧氏投影子问题。

- **论文** [ripALM v3](ripALM-2411.13267v3.pdf)
- **本地代码** [Zig 实现](../experiments/ot/ripalm.zig) · [正则强度基准](../experiments/ot/benchmark_ripalm.py)
- **实验** [线性 OT](../experiments/ot/result.md#zig-ripalm) · [不同 λ 的对照](../experiments/ot/result.md#同一成本矩阵上的-λ-对照)

## PINS

PINS 求解无正则线性 OT。它在内层用 Sinkhorn 和稀疏 Newton 求解熵近端子问题。内层误差满足论文条件时，外层迭代收敛到原始线性 OT 的最优解。它可用于 GW 的 Frank–Wolfe 线性子问题。本地实验使用固定成本的 GW 快照、随机矩阵和 DOTmark 图像。

- **论文** [PINS v2](PINS-2502.03749v2.pdf)
- **本地代码** [Zig 实现](../experiments/ot/pins.zig) · [静态 OT 与流式内存基准](../experiments/ot/benchmark_pins.py)
- **实验** [静态 OT 对照](../experiments/ot/result.md#zig-pins) · [DOTmark 64×64 峰值内存](../experiments/ot/result.md#dotmark-6464-流式内存)

## BAPG

BAPG 交替更新两个分别满足行、列边际的耦合，用固定惩罚促使它们接近。每轮两次缩放，求解 GW 的松弛问题。

- **论文** [BAPG v1](BAPG-2303.06595v1.pdf)
- **代码与实验** [作者代码](https://github.com/squareRoot3/Gromov-Wasserstein-for-Graph) · [本地小图对照](../experiments/gw/result.md)

## A-KL-BAPG

A-KL-BAPG 在固定参数热身后逐步提高罚参数，用射影直径检查控制步长。论文证明边际误差渐近消失，并在附加条件下得到原始 GW 的驻点聚点。

- **论文** [A-KL-BAPG v1](A-KL-BAPG-2610.04264v1.pdf)
- **代码与实验** [本地实现](../experiments/gw/akl_bapg.py) · [本地小图对照](../experiments/gw/result.md)

## Vayer 的 OT 与 GW 耦合结构

这篇论文从运输二部图的回路出发，讨论耦合的极点和稀疏性，并给出 GW 存在稀疏或置换最优解的条件。四格方向用到了文中式 (2.4) 的回路扰动。

- **论文** [Vayer v3](Vayer-2602.16265v3.pdf)
- **笔记** [四格方向上的 GW 损失](../appendices/gw-ideas.qmd#sec-gw-four-cycle)
