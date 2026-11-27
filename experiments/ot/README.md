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

脚本默认读取 [`data/dotmark/`](data/dotmark/) 里的 6 份原始 CSV，即 `CauchyDensity`、`ClassicImages`、`MicroscopyImages` 各自的 `data32_1001.csv` 和 `data32_1002.csv`。也可在命令末尾指定原始 ZIP。数据来自 [DOTmark 1.0 官方站](https://www.stochastik.math.uni-goettingen.de/index.php?id=215%2F)。

脚本在同一批输入上运行原生 EMD、Python 版 POT EMD 和 POT Sinkhorn，输出 CSV。计时包含 API 调用与生成稠密耦合，输入构造、成本归一化和结果校验在计时之外。
