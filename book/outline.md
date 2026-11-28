# 大纲

| 章 | 文件 | 原文 | 验收 |
| --- | --- | --- | --- |
| 1 问题建模 | `chapters/01-formulation.qmd` | §1，式 (1.1)–(1.2) | 推导两个常数项、等价目标和对称成本下的梯度 |
| 2 非精确投影 | `chapters/02-algorithm.qmd` | §2，Algorithm 1，式 (2.1)–(2.3) | 用小矩阵计算正部、边际残差和阈值 |
| 3 收敛证明 | `chapters/03-convergence.qmd` | §2，附录 A–C | 从可行影子序列、误差界和 KL 性质串起证明 |
| 4 代码与实验 | `chapters/04-reproduction.qmd` | §3，附录 D–E | 跑通小例子，核对一次预设和论文口径 |
| 5 闭卷复习 | `chapters/05-review.qmd` | §1–3，附录 A–E | 回答后核对公式、假设和实现诊断 |

## 相关文献

| 编号 | 内容 |
| --- | --- |
| A | [普通最优传输](../appendices/optimal-transport.qmd) |
| B | [GW 求解想法](../appendices/gw-ideas.qmd) |
| C | [Frank–Wolfe 与 EMD](../appendices/gw-frank-wolfe.qmd) |
| D | [平滑近端增广拉格朗日法](../appendices/gw-augmented-lagrangian.qmd) |
| E | [活跃集与信赖域 SQP](../appendices/gw-active-set-sqp.qmd) |
| F | [原始–对偶内点法](../appendices/gw-interior-point.qmd) |
