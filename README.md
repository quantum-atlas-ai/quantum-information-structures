# QuantumInformationStructures

量子信息结构研究主线的 Lean 4 形式化：量子纠错、纠缠与可分性证书、测量和保真度检验。本仓是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，只含 Lean 源码、严格消费者与简要形式化笔记，不含问题卡、研究稿或内部评审记录。

- 包名：`QuantumInformationStructures`；测试库：`QuantumInformationStructuresTests`。
- 工具链：`leanprover/lean4:v4.35.0`，`autoImplicit = false`。
- 依赖：公开库 [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) 锁定在 `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7`（及其传递依赖 Mathlib、Physlib 等），无私有依赖。
- 许可证：Apache-2.0；来源与导出改动见 [NOTICE](NOTICE)。

## 内容

197 个库模块、16 个唯一严格消费者文件，按十个研究主题组织：

| 主题 | 模块 | 内容 |
| --- | ---: | --- |
| `QecReproduction` | 113 | Concepts 15、Foundations 1、OpenQuestions 97：量子信道与测量、Naimark  dilation、CSS/表面/环面/颜色/重复/Shor 码、综合提取与纠错、噪声阈值和子系统码 |
| `AmeEightQuquarts` | 1 | 八 ququart 对角 GHZ 候选的精确边缘阻碍，不排除其他候选 |
| `AmeFourSixLevels` | 4 | 对公开 `Qatlib.Papers.PandyaAME26` 数据、状态、36 军官与精确证书的兼容导入模块 |
| `AbsolutePptSpectrum` | 13 | 3×3 Hildebrand 块、核与有理边界谱的精确算术证书 |
| `NptWerner8` | 12 | 八维 Werner/NPT 证书的有限张量、Choi 表示与核收缩计算 |
| `PPTCompositionReconstruction` | 1 | PPT 块矩阵对的同时秩一分解与 Schur 余量 |
| `ReeQubitFormula` | 1 | 一个两量子比特 REE 切片上的显式 forward-root 证书 |
| `StrongEntropyDecomposition` | 20 | 条件熵比较、经典 fiber lift、集中不等式、矩阵对数反例与一般状态桥 |
| `TolerantHypergraphCertification` | 27 | 容错超图认证的 disjoint/mixed 有限协议、散度界、物理矩阵与自适应决策 |
| `FidelityTestingAdaptivity` | 5 | 单份、多份、耦合与自适应保真度检验模型及经典 gap 界 |

各主题的实际前提与未覆盖边界见 [docs/formalization.md](docs/formalization.md)。`verification/QuantumInformationStructuresTests/` 中 11 个是本线专属消费者，5 个由跨线消费者拆分而来。递归复核补入嵌套的 QEC `Check`、`DecoderTables`、`GeneratedFromCertificates`，以及只导入公开 Pandya 依赖的 `AmeFourSixLevelsConsumer`。`AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`。

## 构建

```bash
lake exe get_cache   # 取公开库与其依赖的预编译产物
lake build           # 构建库与全部严格消费者（含公理审计）
```

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)确认本仓 Qatlib `rev` 受服务支持，并核对请求版本、`effective_revision` 与 `/healthz` 活动 revision 的映射；`supported:false` 或映射不一致时不得提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 维护方式

本仓是按主线冻结的快照，来源提交与逐处改动记录在 `NOTICE`。QEC 的 `QecReproduction.*` 声明命名空间予以保留；公开库的 `Qatlib.Concepts.RealMeasurement.*` 不是同名副本，未据此删除任何 QEC 声明。四个 Pandya 兼容模块及其严格消费者、两个 RelativeEntropy 模块和一个 NPT 消费者改用公开 Qatlib 接口。后续研究增量与公开库回填应分别核对实际 FQN 和严格消费者，而不是按短名近似去重。
