# OPL-2026-QP4 · 第四层量词模式的可实现性分类

本仓库收集对 Takayuki Kihara 提出的第四层量词模式分类问题的研究笔记、证明、Lean 形式化与可复现的计算证书。原题询问三种等价类的数目。项目对其中两问给出了精确计数，另一问剩下一条归约。以下计数为项目研究稿的结论，发表优先性尚未确认。[Problem 3.1 原文](https://arxiv.org/pdf/2608.26628v2#page=7) · [Kihara 的定义与第三层分类](https://arxiv.org/abs/2410.15795)

| 第四层模式 | 项目结论 | 依据 |
| --- | --- | --- |
| Σ⁰₄，普通 many-one 等价 | 13 类 | [代表清单与最后两项分离](outputs/sigma4_final_separations.md) |
| Π⁰₄，普通 many-one 等价 | 5 或 6 类 | [五个已分离的代表与剩余一对](outputs/independent_audit.md) |
| Σ⁰₄，双 many-one 等价 | 17 类 | [13 个普通类内部的双等价类分布](outputs/sigma4_final_separations.md) |

**剩余问题是 `IFE ≤ₘ II` 是否成立。** 记 `I` 为“有无穷多个”，`F` 为“除有限多个外都”，`E` 为“存在”。`IFE` 的见证须给出无界多条成功行，并为每条选中的行给出有效截点。反方向 `II ≤ₘ IFE` 已有归约，因此正方向若成立就是 5 类，若不可归约就是 6 类。T99–T100 给出了若干限制域上的归约，并证明了恢复截点时读取复杂目标标签的必要条件。[研究登记 T1–T100](outputs/research_registry.md) · [T99–T100 完整证明](outputs/pi4_closed_labels_one_exception.md)

## 阅读证明

1. [文献评估](outputs/literature_review.md) 整理两篇 2024 年论文和 2026 年原题的定义、页码与定理编号。
2. [计算结果](outputs/computational_results.md) 给出每侧 61 个压缩模式的覆盖证明。[枚举器](outputs/pattern_search.py) 为每个模式与所选代表之间的正向和反向路径生成[证书](outputs/certificates/)。
3. Σ⁰₄ 下界的证明依次见[初步分离](outputs/fourth_level_separation.md)、[代表之间的比较](outputs/sigma4_remaining_comparisons.md)和[最后两项分离](outputs/sigma4_final_separations.md)。精确计数同时使用有限覆盖和纸笔不可归约证明。
4. [独立审查记录](outputs/independent_audit.md) 核对见证变换与反例。[Lean 源码](outputs/QuantifierPatterns.lean) 验证了模式语法、有限枚举、部分见证变换及若干分离证明所用的引理。完整分类的形式化仍有待完成。

## 复现

从仓库根目录运行下列命令。整理此版本时使用 Python 3.12 和 Lean 4.19.0。两份 Python 程序均只使用标准库，Lean 文件依赖随工具链提供的 `Std`。

```sh
python outputs/pattern_search.py --check
python outputs/certificates/anchored_trace_packets.py --check
lean outputs/QuantifierPatterns.lean
```

第一条命令重新生成五组归约图并逐字节核对已保存的证书。最后一组给出三个上界 13、6、17。第二条核对有限支持模型中的 1,539 个记录包和 12,312 次删除块检查。第三条检查形式化文件，成功时退出码为 0。图中缺少路径仍需数学上的不可归约证明。
