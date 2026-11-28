# GW-iPG 论文研究与复习

研读 Ling Liang 与 Lei Yang 的 *A Provably Convergent and Practical Algorithm for Gromov–Wasserstein Optimal Transport*。原文见 [本地 PDF](papers/GW-iPG-2605.04175v2.pdf) 和 [arXiv:2605.04175v2](https://arxiv.org/abs/2605.04175v2)。

**[在线阅读](https://roowe.github.io/gw-ipg/)**

- [导读](index.qmd) · [研究定义](book/README.md) · [章节大纲](book/outline.md)
- [复现记录](book/reproduction.md) · [闭卷复习](chapters/05-review.qmd)
- [作者代码](examples/GWIPG/) · [上游仓库](https://github.com/liangling98/GWIPG)
- [OT 求解器实验](experiments/ot/README.md)
- [小规模 GW 基线](experiments/gw/result.md) · [论文索引](papers/README.md)

## 本地构建

在仓库根目录运行。Quarto 版本见 [`.quarto-version`](.quarto-version)，中文 PDF 使用 XeLaTeX。

```bash
git submodule update --init --recursive
uv run --no-project scripts/validate.py
quarto render
```

HTML、PDF 和 EPUB 输出到 `_book/`。

## 更新在线书稿

GitHub Pages 已从 `gh-pages` 分支根目录部署。使用已提交、准备公开的 `main` 版本构建。只发布 HTML 时，从发布用的 `_quarto.yml` 中移除 `book` 下的 `downloads: [pdf, epub]`，避免在线版出现失效的下载入口。

```bash
quarto render --to html --site-url https://roowe.github.io/gw-ipg/
```

确认 `_book/` 中只有要公开的文件。下列命令在首页存在且非空时才发布。

```bash
test -s _book/index.html && quarto publish gh-pages --no-render --no-browser
```

`--no-browser` 会跳过 Quarto 的上线探测。推送后，在 Actions 确认 `pages-build-deployment` 成功，再打开在线首页。 [部署记录](https://github.com/roowe/gw-ipg/actions) · [GitHub Pages 设置](https://github.com/roowe/gw-ipg/settings/pages)
