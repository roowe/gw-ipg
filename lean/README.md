# GW-iPG 的 Lean 形式化证明

以 [GW-iPG v2](../papers/GW-iPG-2605.04175v2.pdf) 为准。主入口为 `GWIPG.gw_theorem_2_1`、`GWIPG.proposition_2_1` 和 `GWIPG.gw_theorem_2_2`。

| 原文 | Lean 定理 |
| --- | --- |
| 式 (1.1) 到 (1.2) 的目标分解和最小点等价 | `squaredGWLoss_eq_affine_objective`、`squaredGWLoss_isMinOn_iff` |
| 式 (1.2) 的梯度与光滑性 | `objective_hasGradientAt`、`objective_grad_norm_sub_le` |
| 式 (2.2) 配方及与式 (2.7) 的最小点等价 | `projectionSubproblem_complete_square`、`projectionSubproblem_isMinOn_iff`、`Run.exactShadow_solves_projectionSubproblem` |
| 式 (2.5) 的对偶目标、凸性、连续可微性与边际残差 | `projectionLagrangian_min`、`projectionDual_convex`、`projectionDual_contDiff`、`projectionDual_hasGradientAt` |
| Algorithm 1 与式 (2.3)、(2.4) 的可达性 | `projectionDual_attains`、`projectionDual_minimizer_recovers_projection`、`projectionDual_eventually_accepts`、`algorithm1_well_defined` |
| 备注 2.1 的归一化界和残差极限 | `Run.dual_residual_inner_le`、`Run.marginalResidual_tendsto_zero` |
| 式 (2.6) 的下降界 | `Run.shadow_descent` |
| 定理 2.1 | `gw_theorem_2_1` |
| 式 (2.7) 的精确投影 | `Run.exactShadow_spec`、`ProjectionOn.minimizes` |
| 命题 2.1 的统一投影误差界 | `proposition_2_1` |
| 定理 2.2(1)–(2) 的下降与聚点性质 | `Run.exactShadow_descent`、`Run.exactShadow_analysis` |
| 定理 2.2(3) 的整列收敛 | `gw_theorem_2_2` |
| 备注 2.2 的幂律容差 | `squareTail_powerTolerance_le`、`powerTolerance_exponent_iff`、`powerTolerance_satisfies_2_8`、`exists_nat_powerTolerance_tau`、`powerTolerance_example` |
| 引理 A.1 的边际修复与误差界 | `repair_marginals_l1`、`repair_marginals` |
| 引理 B.1 与式 (B.2) | `uniform_projection_error_bound`、`projection_lipschitz_rhs` |
| 定义 C.1 与一般 KL 一致化命题 C.1 | `KurdykaLojasiewiczAt`、`proposition_C_1` |
| 式 (C.1) 的适当性、闭性、有理指数的图像及 KL 性质 | `meritFunction_proper`、`meritFunction_closed`、`meritFunction_rational_graph`、`gwMeritFunction_eq_coe_iff`、`gwMeritFunction_kl` |
| 附录 E.4 的离散分数换算 | `sphereBenchmarkEstimate_spec` |

`Run` 用式 (2.1) 和 (2.3) 描述满足内层验收条件的迭代。`gw_stationary_iff_zero_mem_limitingSubdifferential` 证明驻点的变分不等式等价于原文的次微分条件。

良定义性证明先用式 (B.2) 建立非负正交锥的线性像闭性，再从投影的变分不等式得到对偶乘子。精确投影提供式 (2.3) 的见证，覆盖零容差与零边际。备注 2.2 用均值定理和望远镜求和保留尾和界中的系数 $1/(2\alpha-1)$。任意 $\alpha>1$ 都能选到满足式 (2.8) 的自然数 $\tau$。

命题 2.1 用两次投影的变分不等式和有限符号模式建立统一常数。定理 2.2 对平方损失的对称距离矩阵成立。Lean 证明利用有限支撑集建立序列上的二次估计，再用式 (2.8) 得到精确投影的有限长度。精确投影和原迭代收敛到同一个驻点。式 (2.8) 与式 (C.1) 的 KL 证明都允许任意实数 $\tau>1$。式 (C.1) 的证明直接构造幂函数，指数取 $\max(1/2,1-1/\tau)$。

§3 和附录 D、E 的实验表、运行时间与投影上限命中率需要逐项运行核对。附录 E.4 的连续球面解析最优值引用外部结果，当前 Lean 项目覆盖该节的离散分数换算。本地已运行的数值样例见[复现记录](../book/reproduction.md)。

在本目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import GWIPG
#print axioms GWIPG.squaredGWLoss_isMinOn_iff
#print axioms GWIPG.projectionSubproblem_isMinOn_iff
#print axioms GWIPG.projectionLagrangian_min
#print axioms GWIPG.projectionDual_convex
#print axioms GWIPG.projectionDual_contDiff
#print axioms GWIPG.projectionDual_hasGradientAt
#print axioms GWIPG.projectionDual_attains
#print axioms GWIPG.algorithm1_well_defined
#print axioms GWIPG.gw_theorem_2_1
#print axioms GWIPG.proposition_2_1
#print axioms GWIPG.gw_theorem_2_2
#print axioms GWIPG.powerTolerance_satisfies_2_8
#print axioms GWIPG.proposition_C_1
#print axioms GWIPG.gwMeritFunction_kl
LEAN
```
