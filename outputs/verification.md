# 第四层分类的 Lean 验证

[论文英文版](../paper/classification/QP4-Liu.pdf) · [中文版](../paper/classification/QP4-Liu-zh.pdf) · [集成定理及公理检查](Verification.lean)

## 结论的范围

| 研究对象 | Lean 中的结论 | 前提 |
| --- | --- | --- |
| 形式推导关系 `Derives` | Σ⁰₄ 普通 13 类、Π⁰₄ 普通 6 类、Σ⁰₄ 双多一 17 类 | [exact_rule_counts](RuleAlgebra.lean)，无外加假设 |
| 同一关系的对偶侧 | Π⁰₄ 双多一 17 类 | [pi_di_rule_count](Splitting.lean)，无外加假设 |
| 任意同侧第四层模式 | 计算两者是否相互可推导 | [rule_test_all](Splitting.lean)，无外加假设 |
| 任意关系 R 的三个商集 | 13、6、17 | [classification](Classification.lean) 要求 `RuleModel R` 与 `Separations R` |
| 以局部见证转换表述的分类 | 13、6、17 | [counts_from_interfaces](Verification.lean) 要求 `RuleModel R` 与 `Interfaces R` |
| Kihara 定义下的可实现性归约 | 见论文的纸笔证明 | 尚未在 Lean 中完成从通用预言机程序到上述条件的推导 |

论文引用的 [a54a680](https://github.com/bujue81-commits/OPL-2026-QP4/tree/a54a680/outputs) 包含下述 Lean 证明和复核脚本。类数适用于任意长度的第四层模式。等价判定只适用于给定层和同侧的模式，不解决任意层的单向归约判定问题。

## 为什么能得到精确计数

1. [QuantifierPatterns](QuantifierPatterns.lean) 给出普通展开、层数和正规化。[FiniteCover](FiniteCover.lean) 从每侧 61 个正规形出发，为三个计数分别检查到代表及返回的推导。正规化的双向吸收将覆盖扩展到所有第四层词。这里的正向规则列在 `Primitive` 和 `Derives` 中。
2. [Degrees](Degrees.lean) 将同侧第四层词按双向关系取商。`HasExactly X n` 要求存在一个从 `Fin n` 到 X 的单射且满射。若每个词都与某个代表等价，且代表两两不等价，按下标取代表的商类就给出所需双射。
3. [Classification](Classification.lean) 对 78、15、136 对代表分别给出分离证明。若假设某方向 p → q，又已有 a → p、q → b，就得到 a → b，与一条分离矛盾。双多一情形还可先取对偶再遗忘双向要求。全体证明共用 13 条分离，其中 Π⁰₄ 普通计数只用 4 条。Python 选择路径，Lean 检查逐步推导及两两覆盖。
4. 为无条件证明形式系统中的分离，[RuleAlgebra](RuleAlgebra.lean) 给出 35 个状态的有限模型。空词取初始状态，前置一个字母就施加表中相应的函数。用位掩码的集合包含解释普通比较，用词和对偶词的两次包含解释双多一比较。包含有自反性和传递性，四个函数保持包含。Lean 检查表的全部状态、吸收步骤和每条原始规则。带任意后缀的规则由后缀的状态归入有限检查。由推导归纳，每条推导都保持比较。13 条指定方向逐一不满足包含，故均不可推导。中间词的长度和层数没有限制。该模型只用于排除形式推导，不能据此排除任意可计算归约。
5. [Classifier](Classifier.lean) 用有限模型计算等价。把两词分别送入代表，目标关系和有限模型中都只有相同的代表才等价，所以二者对等价的判断一致。[Splitting](Splitting.lean) 将这个结论推广到对偶侧，并用 `split_table` 检查 13 × 17 个代表间的普通等价。除相同代表外，恰有以下四对。

| 普通代表 | 同一普通类中的另一个双多一代表 |
| --- | --- |
| EIA | EIF |
| FIA | FIF |
| EAEA | EIEA |
| FAEA | FIEA |

## 13 条局部分离

每个文件都给出相应见证类型、合法性和有限查询条件，并证明满足这些条件的转换不存在。箭头按被排除的方向书写。E、A、I、F 依次表示存在、任意、无穷多、除有限多个外都。

| 被排除的方向 | 证明文件 | 主要论证 |
| --- | --- | --- |
| EA → FAFA、II → AFI | [Amalgamation](Amalgamation.lean) | 合并两个合法见证 |
| IA → EAFA | [Alternation](Alternation.lean) | 交替构造 |
| AFA → EIA、AEA → EIFA | [BranchSeparation](BranchSeparation.lean) | 固定分支后改变自由坐标 |
| FAF → FF、FIA → FEA | [IntervalPatch](IntervalPatch.lean) | 有限区间上的修补 |
| EAEA → FAEA | [TwoBranches](TwoBranches.lean) | 分离两个分支 |
| FAFA → FIA、FAEA → FIFA | [LastGaps](LastGaps.lean) | 在零输入上固定有限查询，再延迟改变一个坐标 |
| AFI → IFE | [CutoffSeparation](CutoffSeparation.lean) | 修补截点 |
| AEA → IFI | [FreeCoordinates](FreeCoordinates.lean) | 柱集中的自由坐标 |
| IFE → II | [MaximalRows](MaximalRows.lean) · [SparseSeparation](SparseSeparation.lean) | 有限极大集与稀疏选行 |

[Conjunction](Conjunction.lean) 还验证了后缀 Q 不含 I 时 AQ → IQ 的有限合取构造、真值相符及双向见证转换。数值编码由满足投影定律的配对提供。

## 尚待验证的语义步骤

- 对 Kihara 的具体关系构造 `RuleModel`，包括各条正向程序的有效性、前缀封闭以及双多一归约共用实例映射的要求。
- 从每个假想归约的程序提取 [Interfaces](Verification.lean) 指定的实例、合法见证转换与有限查询性质。这些蕴含是显式假设。由于各个局部转换已被排除，在逻辑上它们等价于相应的分离假设。集成定理说明需要证明哪些对应关系，本身没有完成提取。
- 特别地，极大行证明在全布尔矩阵空间上工作，不能直接推出只要求在可计算输入上正确的版本。[T104](pi4_final_separation.md) 中后者的论证仍属纸笔证明。

## 复核

在仓库根目录用 Lean 4.19.0 和 Python 3.12 或更高版本运行以下命令。无需 Mathlib 或 Python 第三方包。

```sh
python outputs/check_lean.py
```

可用 `--lean /path/to/lean` 指定可执行文件，用 `--jobs 1` 降低并发。脚本重放五组图证书，核对两份生成的 Lean 证明，在临时目录按依赖编译所有模块，最后打印主要定理的公理依赖。无条件计数只依赖 `propext` 和 `Quot.sound`。集成定理还使用 `Classical.choice`。公理检查不会消除定理类型中列出的前提。
