# OT 求解器实验

Zig 0.17.1 通过 C ABI 调用 POT 0.9.7.post1 的稠密 `EMD_wrap`。从 [PyPI 源码包](https://pypi.org/project/POT/0.9.7.post1/#files) 原样复制的 C++ 源码、头文件和许可证在 `vendor/pot/`。原始算法代码包含 Nicolas Bonneel、Antoine Rolet 和 LEMON 的署名。

`emd.zig` 的 `solve` 接收两组非负边际与行优先 FP64 成本，写入调用方提供的稠密耦合矩阵，返回目标值。边际质量超出容差或求解未达到最优时返回错误。Python 版 `ot.emd` 还负责数组后端转换、边际总量对齐和对偶势后处理。两边的稠密求解都经过上游 `EMD_wrap`。

从仓库根目录运行，以下构建产物路径适用于 macOS。

```bash
(cd experiments/ot && zig build -Doptimize=ReleaseFast test && zig build -Doptimize=ReleaseFast)
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 \
  uv run --with './examples/GWIPG[examples]' --with 'POT==0.9.7.post1' \
  python experiments/ot/benchmark.py \
  experiments/ot/zig-out/lib/libgwipg_emd.dylib
```

静态基准默认读取 [`data/dotmark/`](data/dotmark/) 里的 6 份 32×32 原始 CSV，即 `CauchyDensity`、`ClassicImages`、`MicroscopyImages` 各自的 `data32_1001.csv` 和 `data32_1002.csv`。同目录还包含流式内存实验使用的两份 64×64 `CauchyDensity` CSV。两个实验均可指定原始 ZIP。数据来自 [DOTmark 1.0 官方站](https://www.stochastik.math.uni-goettingen.de/index.php?id=215%2F)。

脚本在同一批输入上运行原生 EMD、Python 版 POT EMD 和 POT Sinkhorn，输出 CSV。计时包含 API 调用与生成稠密耦合，输入构造、成本归一化和结果校验在计时之外。

## 通用线性规划对照

HiGHS、Clp、GLPK 和 GLOP 是可选后端。每个实例冷启动，建立一份有两个约束系数/格子的运输 LP。Zig 通过 C ABI 调用已安装的原生库。

在 macOS 上安装 Homebrew 的 highs、clp 和 glpk，并解压 [OR-Tools 9.15 的 C++ 发布包](https://github.com/google/or-tools/releases/tag/v9.15)。从仓库根目录构建，设 ORTOOLS_PREFIX 为解压后的安装前缀。

~~~bash
(
  cd experiments/ot
  zig build -Doptimize=ReleaseFast \
    -Dhighs-prefix="$(brew --prefix highs)" \
    -Dclp-prefix="$(brew --prefix clp)" \
    -Dcoinutils-prefix="$(brew --prefix coinutils)" \
    -Dglpk-prefix="$(brew --prefix glpk)" \
    -Dglop-prefix="$ORTOOLS_PREFIX" test install
)
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 \
  uv run --with './examples/GWIPG[examples]' --with 'POT==0.9.7.post1' \
  python experiments/ot/benchmark.py experiments/ot/zig-out/lib/libgwipg_emd.dylib \
  --lp highs=experiments/ot/zig-out/lib/libgwipg_highs.dylib \
  --lp clp=experiments/ot/zig-out/lib/libgwipg_clp.dylib \
  --lp glpk=experiments/ot/zig-out/lib/libgwipg_glpk.dylib \
  --lp glop=experiments/ot/zig-out/lib/libgwipg_glop.dylib \
  --output /tmp/gwipg-lp-benchmark.csv
~~~

LP 求解器的时间预算默认 3,000 ms，可用 `--lp-time-ms` 修改。成功求解取三次计时的中位数。达到时间上限时，CSV 记录该次调用的耗时及 `time_limit`。计时包含模型装配和输出耦合，因此总耗时可以超过求解器的时间预算。

通用 LP 的结果须通过数值校验。最小运量至少为 `-1e-10`，边际 L1 残差小于 `1e-7`，归一化成本下的目标值与 POT EMD 相差至多 `2e-7`。超出阈值的结果标记为 `numerical_check_failed`。

## Zig ripALM

[`ripalm.zig`](ripalm.zig) 复现 [ripALM 论文 v3](https://arxiv.org/html/2411.13267v3) 的线性 OT（λ = 0）和二次正则化 OT（λ > 0）。外层采用 Algorithm 1 的相对误差判据 (2.5) 和辅助变量更新 (2.6)，内层采用 Algorithm 2 的半光滑 Newton、Jacobi 预条件共轭梯度和 Armijo 回溯。Newton 矩阵只做乘向量操作。在同一次内层求解中以增量更新势和近端参数，减少接近解时的浮点消去。

冷启动从零向量和零耦合开始。参数为 ρ = 0.99、τ = 5、σ 从 1 开始按 1.5 倍增长至 10,000。外层最多 150 次、每轮最多 300 步 Newton。返回前要求边际 L1 残差及运输成本与可行对偶下界的绝对差均不超过 `5e-8`。此处采用现有静态 OT 基准的精度口径。

~~~bash
(cd experiments/ot && zig build -Doptimize=ReleaseFast test install)
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 \
  uv run --with './examples/GWIPG[examples]' --with 'POT==0.9.7.post1' \
  python experiments/ot/benchmark.py experiments/ot/zig-out/lib/libgwipg_emd.dylib \
  --lp ripalm=experiments/ot/zig-out/lib/libgwipg_ripalm.dylib \
  --output /tmp/gwipg-ripalm-final.csv
~~~

用以下命令对比 λ = 0、0.1、1。也可以重复传入 `--lambda` 指定其他值。输出分别记录原运输成本和二次正则目标。比较二次目标时，给 EMD 耦合也加上相同 λ 的正则项。

~~~bash
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 \
  uv run --with './examples/GWIPG[examples]' --with 'POT==0.9.7.post1' \
  python -B experiments/ot/benchmark_ripalm.py \
  experiments/ot/zig-out/lib/libgwipg_emd.dylib \
  experiments/ot/zig-out/lib/libgwipg_ripalm.dylib \
  --output /tmp/gwipg-ripalm-lambda.csv
~~~

## Zig PINS

[`pins.zig`](pins.zig) 独立实现 [PINS v2 Algorithm 2](../../papers/PINS-2502.03749v2.pdf) 的无正则线性 OT。外层采用熵近端迭代，内层采用 Sinkhorn 热启动、截断预条件 CG 和带 Armijo 回溯的稀疏 Newton。边际要求正质量且总量为 1。图像数据先滤除零质量像素。

实现从独立耦合出发，将每轮的对偶增量累加到两组势中。稠密输入读取现成成本矩阵。流式输入从像素坐标按需计算平方欧氏成本。两种输入都在求解结束时写出稠密耦合，中间耦合由累加势隐式表示。

默认使用 `eta=0.01`，每轮最多 3 次 Sinkhorn 热启动、60 步 Newton，最多 2,000 轮。这是本地基准配置。以原始线性 OT 的可行对偶下界和边际误差估计差距，达到阈值才标记完成。时间或迭代耗尽时，CSV 保留上一个完成外层的指标，Newton 步数包含已执行的步骤。

~~~bash
(cd experiments/ot && zig build -Doptimize=ReleaseFast test install)
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
uv run --with './examples/GWIPG[examples]' --with 'POT==0.9.7.post1' \
  python -B experiments/ot/benchmark_pins.py \
  experiments/ot/zig-out/lib/libgwipg_emd.dylib \
  experiments/ot/zig-out/lib/libgwipg_ripalm.dylib \
  experiments/ot/zig-out/lib/libgwipg_pins.dylib \
  --output /tmp/gwipg-pins-static.csv
~~~

测峰值内存时，用上述命令分别追加 `--memory emd` 和 `--memory pins --time-ms 120000 --tolerance 5e-5`，并为每次运行指定独立的 `--output`。默认数据是 `CauchyDensity` 64×64 的图像 1001 和 1002。两边都输出稠密耦合。峰值 RSS 含 Python 进程、输入成本的生成或流式计算，以及输出耦合。
