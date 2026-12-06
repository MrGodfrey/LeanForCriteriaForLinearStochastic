# 随机控制稿十四个一般接口的双向核验

本项附加核验比较原仓新增的十四个一般接口与年度包 `02225c832e486f94609c135052b0c0261f9c6040` 的相应声明。十四个原仓旧入口仍保留各自的完整调用形式。这里比较新的一般入口；两侧的实际名称、原证明模块与源码 SHA-256 见 [interfaces.json](interfaces.json)。

## 在自己电脑上复验

准备 Python 3 和项目固定的 Lean 4.36.0。分别在本次回移后的原仓 `formalization/`、在年度仓冻结稿的 `arxiv/2610.14975/` 运行 `lake build`，然后在本说明所在目录运行下列命令。请将两个路径设为各自实际的目录。

```sh
python3 replay.py \
  --original "$ORIGINAL_REPO/formalization" \
  --package "$ANNUAL_REPO/arxiv/2610.14975" \
  --output ./my-check
```

程序确认两个 Lean 二进制版本、两个 Mathlib 锁及检出版本、七对相关源码和已构建对象。Lean 依次从原仓环境和投稿包 `.olean` 的公开、server 及 private 部件读取实际类型，把包名与清单里的十四个声明名映射回同一命名空间，复核包内类型能够在原仓环境通过 `Kernel.check`。接着为每一项构造原仓到投稿包、投稿包到原仓的函数，并逐项检查函数确实具有预期的完整依赖类型。源码见 [Transport.lean](Transport.lean)。

八个接口的类型与参数传入方式均相同。原仓新增的 `UniformPositive.inner_pos` 将算子 `T` 和向量 `x` 设为可推断的隐式参数。另五项改变独立 `[Finite ι]` 参数在依赖参数列表中的位置，涉及 `continuous_scalar_of_finite`、`continuous_target_of_finite`、`delayed_tendsto_of_finite`、`usual_initial_constant_of_finite`、`vector_initial_constant_of_finite`。每一对函数均接受任意原始数据、实例与充分假设。详细结果逐条列出调用方式和通往两个方向的验型结果。

附带回执 [verified/result.json](verified/result.json) 保存探针源码及编译对象哈希，[verified/proofs.jsonl](verified/proofs.jsonl) 保存十四项的参数表和二十八个方向的实跑结果。
