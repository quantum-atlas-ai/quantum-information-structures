# 形式化笔记：范围与边界

本笔记只概述公开源码实际覆盖的对象与显式边界，不把某个有限模型或候选证书扩大解释为相应开放问题的完整解答。来源提交和导出改动见 [NOTICE](../NOTICE)，定理的完整类型以其 Lean 声明为准。

## `QecReproduction`（113 个模块）

- `Concepts/QecReproduction`（15）：有限概率、密度矩阵系综、POVM 与测量仪器、量子信道及 Kraus/Choi 表示、完全正映射复合、Naimark  dilation 和 Pauli 辛表示。
- `Foundations/QecReproduction`（1）：私有主元列满足单位元与零元条件时的矩阵秩证书 `rank_eq_card_of_private_pivots`。
- `OpenQuestions/QecReproduction`（97）：重复码、Steane/Reed–Muller、Shor、CSS、旋转表面码、环面码、颜色码、HGP 与子系统码；综合提取、解码、端到端恢复、测量噪声、容错电路、阈值递推和 Floquet honeycomb 实例。

这些模块同时包含一般接口和具体有限模型，不能混为一谈。例如 `EndToEndCorrection` 证明单数据 `X` 错误的 Boolean 提取—解码—恢复，并给出一次测量反例和三次测量修复；该文件明确不覆盖 CNOT 内部门级错误、振幅相位、一般测量模型或阈值定理。其他文件的范围同样以各自声明和文件说明为准。

QEC 声明保留 `QecReproduction.*` 命名空间。公开 Qatlib 的 `Qatlib.Concepts.RealMeasurement.*` 与这套 legacy API 的 FQN 不同，本次没有按短名近似去重或改写证明。

## `AmeEightQuquarts`（1 个模块）

`DiagonalMarginal` 只处理八 ququart 的对角广义 GHZ 候选：对四个常量字符串赋予振幅 `1/2`，计算平方范数和边缘对角元，并精确证明 identity cut 的所需等式不成立。同一候选的一方边缘符合 `I/4`。文件明确不讨论其他向量，因此不是 AME(8,4) 不存在性定理。

## `AmeFourSixLevels`（4 个模块）

`Data`、`State`、`Officers`、`Exact` 是兼容导入模块，分别重导出公开 `Qatlib.Papers.PandyaAME26` 的对应模块；本组不新增定理。公开模块包含 AME(4,6) 的精确系数、状态构造、36 军官解释和精确证书。`AmeFourSixLevelsConsumer` 直接使用该公开命名空间，复核缩放、指标顺序、两方约化、酉展平和行列交叉偏迹。

## `AbsolutePptSpectrum`（13 个模块）

形式化 3×3 Hildebrand 块、特定边界谱和退出谱、行列式与子式、核表示、尾部分段及外点代表等精确有理算术。以 `BoundaryCertificate` 为例，它明确不形式化 partial transpose、绝对 PPT 的酉量词或绝对可分性，也不处理 `AS₃,₃ = APPT₃,₃` 的一般比较。

## `NptWerner8`（12 个模块）

包括 Bell/状态数据、有限张量与 Gram/Choi 表示、分块数据、代表元、因子树和经 `decide +kernel` 检查的有限核收缩。严格消费者独立重述关键类型与小实例。这里的有限证书不自动给出一般 LOCC 或束缚纠缠结论。

## `PPTCompositionReconstruction`（1 个模块）

`PPTDecomposition` 在两个块矩阵及其部分转置均为半正定时给出同时秩一分解：使用 `Ran(C)` 上的 SVD、指定平方根向量和显式半正定 Schur 余量；另保留 Hermitian dilation 的独立构造。具体矩阵前提和余量形式见 `exists_ppt_decomposition`。

## `ReeQubitFormula`（1 个模块）

`ForwardSlice` 在一个对易的两量子比特 REE 切片上构造显式 forward matrix，证明根恒等式、对数除差、迹一性、正性和 partial-transpose witness。文件同时给出非对易人口的反例，明确不解决一般 forward map，也不消除非对易 preimage 中的对数。

## `StrongEntropyDecomposition`（20 个模块）

包括有限条件熵和可交换情形、经典 fiber lift、集中界、基于矩阵对数的反例，以及一般状态的 Pinsker、Taylor、预解式与状态几何桥。两个有限概率模块改用公开 Qatlib RelativeEntropy 接口。

`FiberLift` 中的两变量 fiber 不等式是输入假设，不是该文件重新证明的定理；文件把逐 fiber 的统一因子提升到条件比较。它没有引入 `B` 系统，也不声称完成去除 `B` 的 data-processing 步骤。

## `TolerantHypergraphCertification`（27 个模块）

`Disjoint` 与 `Mixed` 两部分包括有限 copy 记录、Pauli 投影交错、联合散度界、物理密度矩阵和路径、coherent target、连通性、信息势、局部/谱界、自适应决策与停机。结论针对各模块定义的有限协议及显式非负性、支撑、归一化等前提，不外推为未建模噪声或任意自适应策略下的渐近定理。

## `FidelityTestingAdaptivity`（5 个模块）

`Basic` 固定两流单份 POVM 与 root-fidelity promise；`NCopy`、`ClassicalGap`、`Coupled`、`Adaptive` 加入多份经典检验、全变差/Bhattacharyya 界、耦合硬对和自适应决策。

自适应 no-help 结论是固定 horizon 下的 accept-event 层等式：每个自适应规则的接受概率等于其诱导非自适应接受规则的接受概率。模型仍按完整 horizon 的联合律计算接受概率，因此不分析提前停止带来的样本节省、随机种子规则或自适应选择下一数据流的调度。

## 严格消费者与公理

共有 16 个唯一严格消费者文件：11 个本线专属，5 个从跨线文件按主题拆分，保留语句不因拆分改变。递归复核补入嵌套的 `QecReproduction/Check`、`DecoderTables`、`GeneratedFromCertificates`，以及只导入公开 Pandya 依赖的 `AmeFourSixLevelsConsumer`。Tests 聚合另有 1 个编译期公理审计，总计 17 条 import。公理白名单只有 `propext`、`Classical.choice`、`Quot.sound`。
