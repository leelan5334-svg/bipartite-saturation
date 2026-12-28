# 无序二部图的饱和数

**Ordinary and strong saturation of unordered bicliques** · 2026-12-28 复核版

对任意完全二部宿主 $K_{m,n}$ 和禁图 $K_{s,t}$，当禁图的朝向可随补入的边改变时，普通与强饱和数有相同的精确公式。平衡宿主满足 $n\ge t-1+\lfloor(t-s)/2\rfloor$ 时，答案为

$$
(s+t-2)n-\left\lfloor(s+t-2)^2/4\right\rfloor .
$$

原问题 $K_{2,5}$ 在 $n\le4$ 时为 $n^2$，在 $n\ge5$ 时为 $5n-6$。两种最小值相等不意味着所有极值图都相同。另附[边界情形的分类与程序](research/boundary.md)。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[全参数证明](problems/BipartiteSat/一般情形.md) · [特例的计数证明](problems/BipartiteSat/下界证明.md) · [英文研究稿](problems/BipartiteSat/output/pdf/biclique-saturation.pdf) · [独立题面](problems/BipartiteSat/lean/BipartiteSat/General/Statement.lean) · [总定理](problems/BipartiteSat/lean/BipartiteSat/General/Check.lean) · [原题接口](problems/BipartiteSat/lean/BipartiteSat/General/Original.lean) · [小规模穷举](problems/BipartiteSat/verification/general-check.txt) · [相关工作](problems/BipartiteSat/references/README.md)

[边界分类](research/boundary.md) · [枚举程序](research/boundary.py)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 78 项具名定理的导出指纹和 6 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [bipartite-saturation](https://github.com/leelan5334-svg/bipartite-saturation) · 无序二部图的饱和数 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。
