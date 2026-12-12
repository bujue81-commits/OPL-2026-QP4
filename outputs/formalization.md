# T104 形式化与文献记号

本文记录 T104 阶段的结果。后续三个计数的证明、局部见证模型和剩余语义条件见[第四层分类的 Lean 验证](verification.md)。

[Lean 源码](SparseSeparation.lean) · [中文证明](pi4_final_separation.md) · [独立复核](independent_audit.md#t104-的完整分离与类数)

## 文献约定

沿用 [Kihara 2024，§2](https://arxiv.org/html/2410.15795v1#S2) 和 [2026 年会议文集，§3](https://arxiv.org/html/2608.26628v2#S3)。下表将论文对象与本项目使用的简化见证对应起来。

| 文献术语 | 本项目中的含义 | Lean 对象 |
| --- | --- | --- |
| quantifier pattern，定义 2.1、2.6 | 量词模式，E、A、I、F 分别表示 ∃、∀、∃∞、∀∞ | `QP4.Q`、`QP4.Pattern` |
| witness / realizer，定义 2.10 | 见证或实现子。保留外层选择，内层正例从输入搜索恢复 | `WitnessIFE`、`WitnessII` |
| realizability-theoretic many-one reducibility，定义 2.13 | 可实现性意义下的多一归约 ≤ₘ，含实例映射 η 与两个见证转换 | 在真输入子域上抽取必要条件 `Converters Y` |
| r⁻、r⁺ | r⁻ 把源见证送至目标，r⁺ 把目标见证送回源 | `minus`、`plus`，参数按原输入、见证、需求排序 |
| many-one di-reducibility，定义 2.19–2.20 | 双多一归约 ≤dm，原公式与对偶公式共用实例映射，允许各自的见证转换 | T104 只处理 ≤ₘ。模式对偶见 `QP4.dual` |

等价关系 ≡ₘ 和 ≡dm 分别表示相应归约双向成立。目标的“标签”是被选择的外层行号。“必读行”和“证书”是本项目的证明用语。T104 的证明证书与 Python 生成的归约路径证书用途不同。

## 主定理说了什么

命名空间为 `QP4.Sparse.Marker`。主定理为

```lean
theorem ife_not_le_ii (Y : Success) : ¬ Nonempty (Converters Y)
```

这里 `Full y` 表示每条外层行都有某个有效截点，允许行内有有限多个空位。原题只要求无穷多条行成功，故任何全域归约都必须能在这个真输入子域上工作。给定 η，可令 `Y y k` 表示 η(y) 的第 k 行有无穷多个正例。定理允许 Y 为任意关系，无须单独假定其复杂度。

`LocalOn` 只要求在合法输入及见证上，每个输出坐标由某个界以内的信息决定。具体说，前 s 项见证相同，且对所有行 a、所有 i,t < s，矩阵位 y(a,i,t) 相同，便要得到同一输出。这个条件允许无限个 a，通常有限次预言机读取蕴含此条件。程序可以在非法见证上任意补值。由完整实现子得到该接口的理由是内层存在量词可按需搜索，每次完成一个坐标只读取有限信息。此处从程序模型到接口的解释见[证明第 1 节](pi4_final_separation.md)，Lean 未定义通用预言机机器。

## Lean 核验链

1. `toTraces` 从局部见证转换构造开放记录关系。把一段来自旧见证的有限前缀拼到新输入上的合法见证之前，证明记录能重放。这里采用在邻域内保持的语义条件，无须固定机器指令编码。
2. `soundOf` 与 `reverseOf` 在保持已知信息的范围外补正例或制造新空位，分别证明截点可靠性与必读行性质。`forwardOf` 允许把源见证限制在任意严格递增的行序列上。
3. `run` 写入矩阵切片并更新标记。`readPast`、`stableTail`、`restlessTail` 验证旧位不变、稳定标记决定唯一空位、无限移动使该行全满。`matrixFull` 保证构造总在真输入子域内。
4. `semanticScanner` 利用 `packetNear` 验证扫描条件。`noScannedReduction` 将具体阶段与有限伤害证明相连。`highBound` 和 `sparseContradiction` 处理无穷稀疏选行。最终由 `noOpenTraces` 导出主定理。
5. 反方向 `liftII`、`liftTail`、`ii_to_ife`、`ife_to_ii_on_lift` 给出矩阵变换、逐行等价与两个方向的见证函数。

## 两种输入范围

Lean 主定理在全部布尔矩阵上使用上述真输入子域。`semantic` 用经典选择判定某个窗口内所有延拓都满足证据条件，故构造的矩阵未必可计算。形式化采用同步阶段，每轮使用更新前的标记批量处理，标记可以对所有行按需计算，原始读取时刻严格小于阶段数。纸笔版按序扫描有限轨迹，允许读当前切片。这两种调度各自满足所需的稳定性。

若只对可计算原始矩阵要求正确性，参见 [2024 年定义 2.10 前的 Declaration](https://arxiv.org/html/2410.15795v1#S2)。此时要用[第 3 节的有效构造](pi4_final_separation.md)。将具体机器的有限轨迹编码成可计算扫描器并证明它满足 `Scanner`，以及从通用公式的实现关系到上述接口的完整编译，仍未在 Lean 中完成。13、6、17 三个总数还依赖其他纸笔分离和有限覆盖。

## 复验

在仓库根目录使用 Lean 4.19.0 运行 `lean outputs/SparseSeparation.lean`。文件仅导入 Std。可在文件末尾临时加入 `#print axioms QP4.Sparse.Marker.ife_not_le_ii` 核验依赖。此次输出为 `propext`、`Classical.choice`、`Quot.sound`，没有额外公理或占位证明。
