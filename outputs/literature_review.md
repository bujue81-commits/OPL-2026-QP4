# OPL-2026-QP4 文献评估

## 题目与公开进展

OPL-2026-QP4 对应 Barmpalias 等人的 *Open Problems in Mathematical Logic* 第 3 节 Takayuki Kihara 提出的 **Problem 3.1**。arXiv v1 和 v2 都把它列在第 7 页，分别询问 $\Sigma^0_4$ 的 $\equiv_m$ 类数、$\Pi^0_4$ 的 $\equiv_m$ 类数、$\Sigma^0_4$ 的 $\equiv_{dm}$ 类数。Kihara 2024 年预印本的 §5 Question 1（第 42 页）已经提出这三问。给定任意两个前缀、判定 $\langle P\rangle\le_m\langle Q\rangle$ 的算法是会议文献的 Problem 3.2，也是 2024 年预印本的 Question 2。[会议原文 v2，第 7 页](https://arxiv.org/pdf/2608.26628v2#page=7) · [会议原文 v1，第 7 页](https://arxiv.org/pdf/2608.26628v1#page=7) · [Kihara 2024，第 42 页](https://arxiv.org/pdf/2410.15795v1#page=42)

会议原文将第四层分类列为进行中的工作。截止 2026 年 11 月 24 日复查，Kihara 的研究主页仍将与 G. Glowacki 和 K. Takayanagi 合作的 *The fourth level of the realizability-theoretic arithmetical hierarchy* 列为 *in preparation*，条目没有全文链接。按题名、作者组合及会议编号未找到可核查的公开第四层完整分类，也无法核实合作稿的具体结论和优先性。[Kihara 论文目录](https://www.math.mi.i.nagoya-u.ac.jp/~kihara/paper.html) · [会议原文 v2，第 7 页](https://arxiv.org/pdf/2608.26628v2#page=7)

## 定义

记 $E=\exists$、$A=\forall$、$I=\exists^\infty$、$F=\forall^\infty$。模式是由这四个符号组成的有限序列，模式公式在相应前缀后接一个有界公式。$In\,B(n)$ 表示 $\forall b\,\exists n\ge b\,B(n)$，$Fn\,B(n)$ 表示 $\exists b\,\forall n\ge b\,B(n)$。经典层级可以把 $I,F$ 分别展开成 $AE,EA$，然后把相同类型的连续普通量词合成一个块来计算。展开后的首字母决定 $\Sigma$ 或 $\Pi$，块数给出层级。经典层级计算与比较实现子所需的数据不同，对应的单向规则和可用反向规则见下表。[会议原文 v2，第 5–6 页](https://arxiv.org/pdf/2608.26628v2#page=5) · [Definition 2.1、Definition 2.6 与 Observations 2.7–2.8，第 4–5 页](https://arxiv.org/pdf/2410.15795v1#page=4)

用可计算配对将数、Baire 空间对象及其序列统一编码。对带有当前参数 $\bar x$ 的有界矩阵 $\theta$，原文以 $\bar x$ 为实现子，条件是 $\theta(\bar x)$ 为真。等价的见证表示可使用一个由输入恢复的固定数据项。对 $E n\,B(n)$，见证含一个数 $t$ 和 $B(t)$ 的见证。对 $A n\,B(n)$，见证按索引给出各 $B(n)$ 的见证。对 $F n\,B(n)$，还须给出一个阈值 $t$，见证序列在所有 $n\ge t$ 上有效。对 $I n\,B(n)$，见证针对每个下界 $b$ 给出一对 $n_b\ge b$ 与 $B(n_b)$ 的见证。见证以 oracle 形式交给变换器。Definition 2.10 的完整递归定义适用于第四层。Examples 2.11–2.12 中省略的分量依赖这些分量能从实例统一恢复的具体论证。[Definition 2.10 及后文，第 6–7 页](https://arxiv.org/pdf/2410.15795v1#page=6)

$\varphi\le_m\psi$ 需要一个可计算实例映射 $\eta$，使 $\varphi(x)$ 和 $\psi(\eta(x))$ 同真同假，并给出两向可计算的见证转换 $r_-(\alpha,x)$ 和 $r_+(\beta,x)$。$\varphi^d$ 按原顺序对偶化每个量词 $E\leftrightarrow A$、$I\leftrightarrow F$，并否定有界矩阵。对 $\le_{dm}$，原公式和对偶公式的两组见证转换共用同一个 $\eta$。因此 $\le_{dm}$ 在对偶化下保持，且同时蕴含两边的 $\le_m$。分别建立两边的 $\le_m$ 只提供了两份可能使用不同实例映射的证据。[Definitions 2.13、2.19–2.20，第 7–8 页](https://arxiv.org/pdf/2410.15795v1#page=7) · [Kihara 的见证子对象定义，Definitions 3.21–3.23 和 Example 3.27，第 9–11 页](https://arxiv.org/pdf/2403.16027v2#page=9)

模式之间比较的是各自的完备公式。对每个 $Q$，Propositions 2.15、2.21 提供 $Q$-完备、$Q$-双完备的公式。可统一使用 Baire 矩阵上的模式公式 $Q\bar n\, [x(\bar n)=0]$，输入 $x$ 以固定可计算元组编码读取。任意有界矩阵可以逐格编码成 $0/1$，同一个编码在对偶侧表现为取补的矩阵，结果见证逐分支重装。arXiv:2410.15795v1 第 6 页在讨论可计算结构时指定总可计算函数参数，并提及其索引。会议第 5–6 页采用 Baire 空间和可计算映射的叙述。正式分离时应明确证明适用的实例表示及输入域。arXiv:2403.16027v2 的 §2、Examples 3.25–3.27、第 37 页区分了索引、连续与有效的 Baire 空间版本。[Propositions 2.15、2.21，第 7–9 页](https://arxiv.org/pdf/2410.15795v1#page=7) · [Kihara 2024，第 6 页](https://arxiv.org/pdf/2410.15795v1#page=6) · [会议原文 v2，第 5–6 页](https://arxiv.org/pdf/2608.26628v2#page=5) · [见证子对象论文，第 9–11 页](https://arxiv.org/pdf/2403.16027v2#page=9)

## 已有分类

| 模式与关系 | 精确类数 | 代表 |
|---|---:|---|
| $\Pi^0_2,\equiv_m$ | 1 | $AE$ |
| $\Sigma^0_2,\equiv_m$ | 3 | $F<_{m}FA<_{m}EA$ |
| $\Sigma^0_3,\equiv_m$ | 3 | $FE<_{m}FI<_{m}EAE$ |
| $\Pi^0_3,\equiv_m$ | 5 | $AEA,\ IFA,\ IA,\ AFA,\ AF$ |
| $\Pi^0_3,\equiv_{dm}$ | 7 | $AEA,\ IEA,\ IFA,\ IF,\ IA,\ AFA,\ AF$ |

第二层见会议第 6–7 页及 2024 年层级论文 Fact 1（第 8 页）、Proposition 2.24（第 9 页）。第三层代表元的覆盖见 Theorem 4.1 和 Figure 4（第 29–30 页），精确性依赖 §4.2 的分离及第 37 页的汇总。第三层的 $\Sigma^0_3$ 双等价类可按字母对偶得到，共七类。[会议原文 v2，第 6–7 页](https://arxiv.org/pdf/2608.26628v2#page=6) · [Theorem 4.1 与 Figure 4，第 29–30 页](https://arxiv.org/pdf/2410.15795v1#page=29) · [§4.2，第 33–37 页](https://arxiv.org/pdf/2410.15795v1#page=33)

第一篇论文研究的见证子对象范围更广。Theorems 5.41–5.42 将最终为零的序列 $\mathrm{Fin}$ 与有界序列 $\mathrm{BddSeq}$ 分别联系到唯一见证和递增见证。Theorem 5.46 给出包含 $\mathrm{Fin}$、$\mathrm{BddSeq}$、$\mathrm{HalfTruth}_{\Sigma^0_2}$、$\mathrm{DisFonn}$、$\mathrm{Truth}_{\Sigma^0_2}$ 的五项严格链。三类模式的计数来自会议原文及层级论文，五项链的对象来自更广的表示空间子对象框架。[第一篇论文 Theorems 5.41–5.42、5.46，第 28–31 页](https://arxiv.org/pdf/2403.16027v2#page=28) · [会议原文 v2，第 6–7 页](https://arxiv.org/pdf/2608.26628v2#page=6)

单个公式的前缀与该模式的完备度数也需分别核对。例如，会议第 6 页将有界性写成 $\exists n\,\forall k\,x(k)\le n$。这是 $EA$ 形式的一个实例。层级论文 Observation 3.1 给出的有界性度数是 $\langle FA\rangle$，严格低于 $\langle EA\rangle$。因此模型验证应针对每个模式的通用矩阵，而具体自然问题须另证完备性。[会议原文 v2，第 6 页](https://arxiv.org/pdf/2608.26628v2#page=6) · [Observation 3.1，第 10 页](https://arxiv.org/pdf/2410.15795v1#page=10)

## 可直接引用的归约

下表中的 $\le_m$、$\le_{dm}$ 比较完备公式。一个模式可以经公开规则得到多条路径，路径组合须保持同一种归约类型，或显式使用 $\le_{dm}\Rightarrow\le_m$。

| 归约或等价 | 已核对的出处 |
|---|---|
| 在任意前后文中 $I\to AE,\ F\to EA,\ EE\to E,\ AA\to A$，以及插入任意单个量词。对同符号合并，逆向可由插入得到。 | [Definition 2.3，第 4–5 页](https://arxiv.org/pdf/2410.15795v1#page=4) · [Observation 2.17，第 8 页](https://arxiv.org/pdf/2410.15795v1#page=8) · [Observation 2.22，第 9 页，含双归约](https://arxiv.org/pdf/2410.15795v1#page=9) |
| 对已知 $\le_m$ 或 $\le_{dm}$ 归约，在两侧加同一个外前缀仍成立。 | [Lemma 2.23，第 9 页](https://arxiv.org/pdf/2410.15795v1#page=9) |
| $AE\le_m I$，故 $AE\equiv_m I$。此外 $E\le_{dm} I$，对偶给出 $A\le_{dm} F$。 | [Propositions 2.24–2.25，第 9 页](https://arxiv.org/pdf/2410.15795v1#page=9) |
| $EAE\equiv_{dm}EAI\equiv_{dm}EFI\equiv_{dm}EFE$。 | [Theorem 4.2(1) 与 Proposition 4.3，第 30–31 页](https://arxiv.org/pdf/2410.15795v1#page=30) |
| $EAE\equiv_m EIE\equiv_m EI$。另一组为 $FAE\equiv_m FAI\equiv_m FIE\equiv_m FI$。 | [Theorem 4.2(2)–(3)，第 30 页](https://arxiv.org/pdf/2410.15795v1#page=30) |
| $AEA\equiv_m IEA\equiv_m IEF$，其证明还给出 $IEA\equiv_{dm}IEF$。另有 $IF\equiv_m IA$。 | [Theorem 4.2(4)–(5) 与 Propositions 4.4–4.5，第 30–32 页](https://arxiv.org/pdf/2410.15795v1#page=30) |
| $AFA\le_m IFA$，$AF\le_m IF$。 | [Propositions 4.6–4.7，第 32 页](https://arxiv.org/pdf/2410.15795v1#page=32) |

第三层分离可用作第四层方法的基准。层级论文定义 4.8 的见证合并性要求从至少含有一个正确见证的有限表统一提取正确见证。Lemma 4.9 和 Propositions 4.10–4.11 用该性质排除从有限析取测试问题到若干目标的归约。Theorems 4.12–4.15 使用有限输入及见证信息固定相关计算，再延拓或修改实例，给出方向敏感的严格性和不可比性。第一篇论文 Lemma 5.47 的分裂引理则给出特定实例处对见证转换的限制。应用到第四层时须重新证明合并算子的定义域或延拓引理，该条件取决于完整的嵌套见证结构。[层级论文 §4.2，第 33–37 页](https://arxiv.org/pdf/2410.15795v1#page=33) · [第一篇论文 Lemma 5.47，第 31 页](https://arxiv.org/pdf/2403.16027v2#page=31)

有两个特别直接的回归测试。第一，$AE\equiv_m I$ 的对偶是 $EA$ 与 $F$，而 $F<_{m}EA$。第二，$EA$ 与 $F$ 经典地同属第二层，$\langle EA\rangle\not\le_m\langle F\rangle$ 说明反向展开 $EA\to F$ 无法作为通用吸收规则。对较高层文献归约，只在验证过的左前缀上下文中直接实例化 Lemma 2.23。右后缀变化需要相应构造。[Fact 1，第 8 页](https://arxiv.org/pdf/2410.15795v1#page=8) · [Lemma 2.23 和 Proposition 2.24，第 9 页](https://arxiv.org/pdf/2410.15795v1#page=9)

## 第四层研究路线

1. **证明有限覆盖。** 对相邻普通量词的重复应用双向配对归约，保留广义量词及其顺序。用经典展开的块数证明代表前缀长度上界，生成 $\Sigma^0_4$、$\Pi^0_4$ 的有限代表表。第三层类似覆盖的可核查先例是 Proposition 2.9（第 5–6 页）以及 Theorem 4.1 的证明（第 32–33 页）。[有限覆盖先例，第 5–6 页](https://arxiv.org/pdf/2410.15795v1#page=5) · [第三层证明，第 32–33 页](https://arxiv.org/pdf/2410.15795v1#page=32)
2. **将可移植的归约写成证书。** 把已知吸收、同外前缀提升、第三层双等价逐条核对后进入闭包。每条路径说明使用的定理与上下文。双归约保留正反侧共用的实例映射。强连通分量的数目在覆盖得到证明后给出真实等价类数的上界。
3. **集中证明分离。** 在覆盖后的图中找出仍可能合并的代表。优先从末端见证分量的可恢复性、有限见证合并性质、有限前缀扰动入手。尝试推广具体构造时，先建立对整个输入域有效的实例映射和所有见证转换，再把它录入为新的边。
4. **验证分类结论。** 三个精确计数各自需要覆盖与分离。充分条件是为每对不同候选类证明至少一个方向不可归约，或证明一个在等价下保持、且能区分各候选类的不变量。有限枚举负责查验覆盖范围和归约证书，分离仍需完整数学证明。全层级算法则属于 Problem 3.2。[会议原文 v2，第 7 页](https://arxiv.org/pdf/2608.26628v2#page=7)

## 版本与引文

- George Barmpalias 等，*Open Problems in Mathematical Logic*，arXiv:2608.26628v2，本文题目见 §3，Problem 3.1，第 7 页。[arXiv 版本记录](https://arxiv.org/abs/2608.26628)
- Takayuki Kihara，*Many-one reducibility with realizability*，arXiv:2403.16027v2，2024 年 6 月 2 日，37 页。*The Journal of Symbolic Logic* 的 First View 记录为 2025 年 1 月 27 日，1–39 页，DOI 10.1017/jsl.2024.68。本文的定理页码对应预印本。[预印本](https://arxiv.org/pdf/2403.16027v2) · [Cambridge Core](https://doi.org/10.1017/jsl.2024.68)
- Takayuki Kihara，*The arithmetical hierarchy: a realizability-theoretic perspective*，arXiv:2410.15795v1，2024 年 10 月 21 日，43 页。名古屋大学的教员成果记录列出 *Journal of Mathematical Logic*（2026），DOI 10.1142/S021906132650011X。已核对的定理编号和页码来自 arXiv v1。期刊全文未能通过出版方链接核对。[预印本](https://arxiv.org/pdf/2410.15795v1) · [名古屋大学书目记录](https://profs.provost.nagoya-u.ac.jp/html/100009792_ronbn_1_ja.html) · [期刊 DOI](https://doi.org/10.1142/S021906132650011X)

## 对剩余 Π⁰₄ 比较的补查

Kihara 的论文目录将与 Glowacki、Takayanagi 合作的第四层稿件列为准备中。本次检索未找到判定 IFE≤ₘII 的公开证明。[Kihara 的论文目录](https://www.math.mi.i.nagoya-u.ac.jp/~kihara/paper.html)

Kihara–Ng 的游戏化 Katětov 归约允许反复查询。其 Theorem 3.23 和 Corollary 3.26 的 Fubini 平方等价在这一归约概念下成立。应用于本题还需要把策略变成同一实例映射上的双向见证转换。[Kihara–Ng，§3.3](https://arxiv.org/html/2602.08138v2#S3.SS3)

## 跳跃后二点闭选择与第四层证据

在强 Weihrauch 归约下，$\mathrm{WKL}'\equiv_{\mathrm{sW}}\widehat{\mathrm{LLPO}'}\equiv_{\mathrm{sW}}\widehat{C_2'}$，其中 $C_2$ 是二点离散空间上的闭选择，帽号是可数并行化，撇号是输入表示的 Weihrauch 跳跃。Brattka–Gherardi 的 Theorem 8.2 给出 $\mathrm{WKL}\equiv_{\mathrm{sW}}\widehat{\mathrm{LLPO}}$。Brattka–Gherardi–Marcone 在 Definition 3.3 后给出 $C_2\equiv_{\mathrm{sW}}\mathrm{LLPO}$，Propositions 5.6(2)、5.7(3) 分别保证跳跃保持强归约及与可数并行化交换。Corollaries 11.7、11.11–11.12 还明确给出与各空间 Bolzano–Weierstraß 问题的对应。这些等价可以比较相应的见证搜索问题。要据此证明 $\le_m$ 边，仍须核对真假实例与同一实例映射下的双向见证转换。[Brattka–Gherardi，Theorem 8.2](https://arxiv.org/pdf/0905.4679) · [Brattka–Gherardi–Marcone，arXiv v3，第 13 页](https://arxiv.org/pdf/1101.0792v3#page=13) · [Corollaries 11.7、11.11–11.12，第 32–33 页](https://arxiv.org/pdf/1101.0792v3#page=32)

Kihara 层级论文的 arXiv 版本记录仍只有 v1。可核查的完整模式表是第三层的 Figure 4。第四层本项目的 $AFE<_{m}II$ 可与 Proposition 4.5 的 $IF\equiv_m IA$ 比较（反向见 Proposition 2.25）。第三层构造由已知截点对有限多个可判定矩阵值作检查，第四层构造利用迟到正例的时刻转移截点。项目给出的两个 $\Sigma^0_4$ 精确计数及 $AFE<_{m}II$ 均有项目证明。可访问的原始文献没有提供这三项第四层结论，期刊版全文与未公开合作稿仍待核查。[arXiv 版本记录](https://arxiv.org/abs/2410.15795) · [Figure 4，第 30 页](https://arxiv.org/pdf/2410.15795v1#page=30) · [Proposition 4.5，第 31–32 页](https://arxiv.org/pdf/2410.15795v1#page=31) · [第四层项目证明](pi4_delayed_positive_reduction.md) · [Σ⁰₄ 代表清单](sigma4_final_separations.md)

## 固定实例的枚举度

Taeyoung Em 的预印本 *Controlling The Skips of Arithmetic Sets*（arXiv:2610.14399v1，2026 年 10 月 9 日，34 页）在 §3 的 Theorem 3.2 构造了一个 $\Pi^0_2$ 集，证明其枚举度不含内枚举集。要把这个结果用于固定 IFE 实例的分离，须另证下面的实现条件：该枚举度的完整枚举问题与某个固定 IFE 真实例的见证问题 Medvedev 等价。IFE 要求选出的有效截点对在**源行号**上无界，而一个固定成功行已经有无限多个有效截点。这个区别使得普通内枚举性的分离不能直接判定 IFE。固定 AFE 实例的相应分离途径已由本项目的正向归约排除。[预印本记录](https://arxiv.org/abs/2610.14399v1) · [Theorem 3.2，第 31 页](https://arxiv.org/pdf/2610.14399v1#page=31) · [固定 AFE 实例的 $\Pi^0_2$ 内枚举代表](pi4_delayed_positive_reduction.md)

## 有限分块与未知标签删除

Talagrand 的 Theorem 21(ii) 用两两不交的有限块刻画第一纲滤子。改取对偶理想后，所需条件是任何理想成员都只能完整包含有限多个块。Farkas、Khomskii 与 Vidnyánszky 的 Theorem 1.7 在理想的表述中列出等价条件，即 Baire 性质、第一纲性，以及存在满足该条件的有限分块。这是已有的经典分块定理。在本项目的标签复制方案中，若分块给定且可计算，未知删除只会完全抹去有限多个原标签，枚举残存副本时即可计算其原标签。经典定理本身只保证分块存在。由候选归约的必读行和精确见证恢复得到的有效抗删除结论及其必要条件，属于本项目的条件性推导。[Talagrand，*Compacts de fonctions mesurables et filtres non mesurables*，Theorem 21](https://matwbn.icm.edu.pl/ksiazki/sm/sm67/sm6712.pdf) · [Farkas、Khomskii 与 Vidnyánszky，*Almost disjoint refinements and mixing reals*，Theorem 1.7，第 27 页](https://www.impan.pl/shop/en/publication/transaction/download/product/92264) · [必读行](pi4_essential_rows.md) · [精确见证恢复](pi4_exact_witness_retraction.md)

## 目标标签的局部复杂度

Kihara 在 2026 年文集把第四层等价类计数列为 Problem 3.1，任意有限模式间归约的统一判定算法另列为 Problem 3.2。Brattka 的 *Stashing and Parallelization Pentagons* 命题 5.2 用对角避同描述排除一个自然数的选择问题。本文项目 T99 的计算记录借助一处可变空位否定一个截点或一整组截点，还要检验源矩阵、目标真值和双向见证的类型。文献检索未确认相同承诺域的标签界已发表，也未确认首创性。[2026 年原题，§3](https://arxiv.org/html/2608.26628v2#S3) · [Brattka，命题 5.2](https://lmcs.episciences.org/8872/pdf)

Wadge 引理的跨空间版本见 Carroy、Motto Ros、Scamperti 命题 2.1。T100 只对 Borel 集应用这个引理，相应博弈的决定性由 Martin 的定理在 ZFC 中给出。因此在零维 Polish 空间里，\(G_\delta\) 集一旦不是 \(F_\sigma\)，便在连续原像下为 \(\boldsymbol\Pi^0_2\) 完备。T100 另证对任一候选归约，在同一稠密 \(G_\delta\) 输入集上每次恢复截点都须读取一个处处邻近该输入仍然完备的接受谓词。这个必读结论来自项目的有限扰动证明。[Carroy 等，§2.1](https://arxiv.org/html/2302.01319#S2.SS1) · [Martin，*Borel determinacy*，pp. 363–371](https://annals.math.princeton.edu/1975/102-2/p06) · [T99–T100](pi4_closed_labels_one_exception.md)
