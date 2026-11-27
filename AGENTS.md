# AGENTS.md

- 写章、调整章节顺序时，读 [研究定义](book/README.md) 和 [大纲](book/outline.md)。章节改名或换序时同步 `_quarto.yml`。
- 核对公式、定理和实验表时，以 `papers/GW-iPG-2605.04175v2.pdf` 为版本基准，注明原文编号。
- 复现时，读 [复现记录](book/reproduction.md) 和子模块的 `docs/reproducing.md`。记录提交、命令、参数和实际输出。
- 修改书稿后运行 `uv run --no-project scripts/validate.py` 和 `quarto render --to html`。整书用 `quarto render` 检查三种格式。
