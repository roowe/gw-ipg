# GW-iPG 论文研究与复习

研读 Ling Liang 与 Lei Yang 的 *A Provably Convergent and Practical Algorithm for Gromov–Wasserstein Optimal Transport*。原文见 [本地 PDF](papers/GW-iPG-2605.04175v2.pdf) 和 [arXiv:2605.04175v2](https://arxiv.org/abs/2605.04175v2)。

- [导读](index.qmd) · [研究定义](book/README.md) · [章节大纲](book/outline.md)
- [复现记录](book/reproduction.md) · [闭卷复习](chapters/05-review.qmd)
- [作者代码](examples/GWIPG/) · [上游仓库](https://github.com/liangling98/GWIPG)
- [OT 求解器实验](experiments/ot/README.md)
- [小规模 GW 基线](experiments/gw/result.md) · [论文索引](papers/README.md)

在仓库根目录运行。Quarto 版本见 [`.quarto-version`](.quarto-version)，中文 PDF 使用 XeLaTeX。

```bash
git submodule update --init --recursive
uv run --no-project scripts/validate.py
quarto render
```

HTML、PDF 和 EPUB 输出到 `_book/`。
