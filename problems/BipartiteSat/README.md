# 无序完全二部图饱和数

[中文完整证明](一般情形.md) · [五页英文稿](output/pdf/biclique-saturation.pdf) · [独立题面](lean/BipartiteSat/General/Statement.lean) · [原题答案](lean/BipartiteSat/General/Original.lean) · [重编译记录](verification/all.txt) · [复跑说明](../../VERIFY.md)

**两个原定目标均已证明。** 在 $K_{n,n}$ 中，每条缺边都可以选择自己的朝向。对 $K_{2,5}$，最小边数在 $n\le4$ 时为 $n^2$，在 $n\ge5$ 时为 $5n-6$。对每个 $t\ge2$，只要 $n\ge t-1+\lfloor(t-2)/2\rfloor$，答案就是 $tn-\lfloor t^2/4\rfloor$。题面文件 [BipartiteSat.lean](lean/BipartiteSat.lean) 保持原样。

例如 $n=5$ 时，保留第一行、第一列的全部边，保留 $(2,2)$，再在最后三行三列之间连满。共 $9+1+9=19$ 条边。原图每侧只有一个点的度超过 4，每条缺边都连到度为 4 的点。补入后，该点和同侧的全邻接点正好给出一个 $K_{2,5}$。下界见[中文证明第一节](一般情形.md)。

## 一般定理

设 $1\le s\le t$，宿主为 $K_{m,n}$，其中 $0\le m\le n$。补任一条缺边时，新出现的 $K_{s,t}$ 必须经过该边。允许原图已有副本称为强饱和，另外要求原图不含副本称为普通饱和。记 $x_+=\max(x,0)$，令

$$
\Delta=((t-s)-(n-m))_+,\qquad k=\min\{(m-t+1)_+,\lfloor\Delta/2\rfloor\}.
$$

**普通饱和与强饱和的最小边数相同**，对全部参数都等于

$$
\boxed{mn-(m-s+1)_+(n-t+1)_+-k(\Delta-k).}
$$

当 $m=n$ 且 $n\ge t-1+\lfloor(t-s)/2\rfloor$ 时，化为
$(s+t-2)n-\lfloor(s+t-2)^2/4\rfloor$。这对应 [Moshkovitz 与 Shapira 的强饱和猜想 1](https://arxiv.org/pdf/1209.3598#page=13) 和 [Chakraborti、Chen 与 Hasabnis 列出的普通饱和猜想 1.1](https://arxiv.org/pdf/2009.07651#page=2)。平衡大阶构造出自已有文献。这里的证明和检验在本地完成，尚未经同行评审，未作首创性认定。

## 怎样看证明

- **只看 $K_{2,t}$。** [中文证明第一节](一般情形.md)用共同邻点定义两个辅助图，按两种顺序收缩分量即可得到大阶公式的下界。这个短证是纸笔附录。另有一份[独立的 $K_{2,5}$ 组合证明](下界证明.md)，已形式化，单独给出的阈值是 $10^{18}$。
- **看全部参数。** 对缺边位置赋有理数，已有边上赋零。先用列上的插值关系读出信息，再在第一轮的核上读行。第一轮的核包含低次多项式的求值向量，第二轮又有固定的零位置，这两条一起限制维数。详细计数见[秩不等式](lean/BipartiteSat/General/Rank.lean)和[优化](lean/BipartiteSat/General/Arithmetic.lean)。
- **核对题意。** [独立题面](lean/BipartiteSat/General/Statement.lean)只导入有限集的基础库，直接用边集、矩形、补一条边和最小值。主结论 [UnorderedBiclique.solved](lean/BipartiteSat/General/Check.lean) 没有外加图论假设。另一条[原题桥接证明](lean/BipartiteSat/General/Original.lean)直接证明 `FirstTarget` 和 `FamilyTarget`。

## 检验范围

完整重编译从空的本地输出目录开始，覆盖 [32 个模块和 78 项定理](verification/all.txt)。审计只允许 `propext`、`Classical.choice` 和 `Quot.sound`。有关[六个检查程序的说明](../../VERIFY.md)另列。

[独立穷举](tools/general_check.py)以完整矩形为判据，在 $1\le m\le n\le5$、$1\le s\le t\le n+1$ 内核对了 440,920 个行置换等价类，共 210 组参数、420 个最小值。另有 119,574 组构造与优化检算，83,391 组含空宿主和过大禁图的公式对照，见[检算日志](verification/general-check.txt)。这些实验不参与一般定理的证明。

在本目录运行 `.\verify.ps1` 可重做有限检算和全部 Lean 证明。只做有限检算可用 `.\verify.ps1 -ChecksOnly`。详见[环境与命令](../../VERIFY.md)。
