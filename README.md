# OPL-2026-QP4 · 第四层量词模式的可实现性分类

本仓库收集对 Takayuki Kihara 提出的第四层量词模式分类问题的研究笔记、证明、Lean 形式化与可复现的计算证书。原题询问三种等价类的数目。本项目研究稿给出三个计数，已做项目内复核，尚待外部同行审查，未确认发表优先性。[Problem 3.1 原文](https://arxiv.org/pdf/2608.26628v2#page=7) · [Kihara 的定义与第三层分类](https://arxiv.org/abs/2410.15795)

**完整论文 · Chenchen Liu**　[中文版 PDF](paper/classification/QP4-Liu-zh.pdf) · [English PDF](paper/classification/QP4-Liu.pdf) · [LaTeX](paper/classification/main.tex) · [Typst](paper/classification/main.typ)

**Lean 4.19**　[验证范围与证明索引](outputs/verification.md) · [无条件的形式系统计数](outputs/RuleAlgebra.lean) · [四组分裂与等价判定](outputs/Splitting.lean) · [语义接口与集成定理](outputs/Verification.lean)

| 第四层模式 | 项目结论 | 依据 |
| --- | --- | --- |
| Σ⁰₄，多一等价（≡ₘ） | 13 类 | [代表清单与最后两项分离](outputs/sigma4_final_separations.md) |
| Π⁰₄，多一等价（≡ₘ） | 6 类 | [最后一对的分离与六类计数](outputs/pi4_final_separation.md) |
| Σ⁰₄，双多一等价（≡dm） | 17 类 | [13 个普通类内部的双等价类分布](outputs/sigma4_final_separations.md) |

Lean 已无条件证明本仓库规则系统中相互可推导的类数为 13、6、17，并验证对偶侧的双多一类数为 17。13 项局部分离均有独立的见证模型证明。要在 Lean 中获得 Kihara 原始语义下的计数，还需验证正向规则的语义可靠性，并从预言机程序导出局部转换接口。论文给出纸笔论证。

**最后一对的分离为 `II <ₘ IFE`。** 记 `I` 为“有无穷多个”，`F` 为“除有限多个外都”，`E` 为“存在”。`IFE` 的见证须给出无界多条成功行，并为每条选中的行给出有效截点。[T104](outputs/pi4_final_separation.md) 用可移动空位构造一张可计算矩阵，再把见证限制到稀疏行集，证明任何候选反向程序都会与正向程序冲突。证明允许两台程序随时读取原输入。

[研究登记 T1–T104](outputs/research_registry.md) · [独立复核](outputs/independent_audit.md#t104-的完整分离与类数) · [Lean 中的有限伤害与稀疏选行](outputs/SparseSeparation.lean)。较早笔记保留当时的未决状态。这里的计数没有回答任意层归约的判定问题（Problem 3.2）。

## 阅读证明

[术语对照与形式化范围](outputs/formalization.md) 说明 Kihara 的实现子、实例映射和见证转换如何对应 Lean 定义。`QP4.Sparse.Marker.ife_not_le_ii` 已在完整布尔矩阵空间的简化见证模型中通过检查。仅允许可计算输入的加强版另有纸笔证明。

1. [文献评估](outputs/literature_review.md) 整理两篇 2024 年论文和 2026 年原题的定义、页码与定理编号。
2. [计算结果](outputs/computational_results.md) 给出每侧 61 个压缩模式的覆盖证明。[枚举器](outputs/pattern_search.py) 为每个模式与所选代表之间的正向和反向路径生成[证书](outputs/certificates/)。
3. Σ⁰₄ 下界的证明依次见[初步分离](outputs/fourth_level_separation.md)、[代表之间的比较](outputs/sigma4_remaining_comparisons.md)和[最后两项分离](outputs/sigma4_final_separations.md)。精确计数同时使用有限覆盖和纸笔不可归约证明。
4. [独立审查记录](outputs/independent_audit.md) 核对见证变换与反例。[Lean 源码](outputs/QuantifierPatterns.lean) 验证了模式语法、有限枚举、部分见证变换及若干分离证明所用的引理。完整分类的形式化仍有待完成。

## 复现

从仓库根目录运行下列命令。使用 Python 3.12 或更高版本和 Lean 4.19.0，仅依赖标准库。

```sh
python outputs/check_lean.py
python outputs/certificates/anchored_trace_packets.py --check
```

第一条命令核对五组归约图、两份生成证明，随后从空目录编译全部 Lean 模块并打印主要定理的公理依赖。第二条单独核对有限支持模型中的 1,539 个记录包和 12,312 次删除块检查。图中缺少路径仍需数学上的不可归约证明。
