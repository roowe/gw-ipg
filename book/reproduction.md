# 复现记录

## 作者代码

[GWIPG](https://github.com/liangling98/GWIPG) 固定在子模块 `examples/GWIPG`。从本仓库根目录运行。

```bash
git submodule update --init --recursive
uv run --with ./examples/GWIPG python examples/GWIPG/examples/quickstart.py
uv run --with './examples/GWIPG[examples]' gwipg-paper --list
```

快速样例用种子 42 生成 12 × 15 耦合，启用固定外层步长和严格投影失败处理。它检查外层退出状态与每次内层残差。实验预设和归档数据见 [paper_presets.json](../examples/GWIPG/src/gwipg/benchmarks/paper_presets.json) 与 [paper_results](../examples/GWIPG/paper_results/README.md)。

## 本地实跑

2026-11-27 · macOS arm64 · Python 3.15 · GWIPG `c25ed57`

```text
Coupling: (12, 15); loss: 0.030716
Marginal residual: 3.534e-09; status: converged
Inner residual failures: 0
```

## 待复查的参数差异

原文附录 E.1 写主 SNARE-seq 运行使用 $\varepsilon_k=(k+1)^{-3}$。上游报告用 `proj_tol_scale=0.05`、`expon=2.1`、`proj_lr_const=1.5` 复得样本数 250 和 1047 的归档结果，两次运行的种子均为 0。复查时分别记录论文配置和归档预设。见 [上游复现说明](../examples/GWIPG/docs/review_notes.md#reproducibility-finding-requiring-manuscript-review)。
