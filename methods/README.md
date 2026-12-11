# 重放两种 RTL 等价检查

Polycheck V17 可以直接读取两份组合 Verilog，用固定位宽的多项式规范化证明等价。共享乘法实验则把共享变换前后的整个组合图编码成一个查询，寻找相同输入下的输出差异。两个入口可以各自运行。

从仓库根目录进入 `methods`，校验原文件并用 Python 标准库运行六个源级检查。本次核验使用 CPython 3.10.12。

```sh
cd methods
sha256sum -c original-files.sha256
python3 -B check_examples.py
```

## Polycheck V17

下面的例子比较 `a*b + a*c` 与 `a*(b+c)`。三个输入和输出都是 8 位。检查器在模 256 的环中把两个表达式化成同一规范形，在 JSON 中给出 `status: proved`、端点 SHA-256 和各输出的证明记录。

```sh
python3 -B polycheck/polycheck_v17.py \
  --left examples/expanded.v --right examples/factored.v
```

把右端换成 `examples/narrow_sum.v` 后，中间线网只保留和的低 4 位。取 `a=1, b=15, c=1`，左端得到 16，右端得到 0。检查器返回 `not_established`，这组具体输入另行解释了原因。使用 `--out receipt.json` 可以把完整回执写入一个新文件。CLI 获证时退出码为 0，未决、语法超出支持范围、超出预算时均为 1，具体原因见 JSON。

另一个例子把两个乘法输出之后的 mux 移到单个乘法器的输入端。默认配置穷举一个选择位的两种取值，两个分支都得到相同规范形。

```sh
python3 -B polycheck/polycheck_v17.py \
  --left mul_uf/controls/known_equal/pre.v --right mul_uf/controls/known_equal/post.v
```

对同一对文件加上 `--branch-limit 1`，V17 转用类型化 mux 结构比较。mux 在两端的位置不同，此时返回 `not_established`。这是一对确实等价却未获证的输入。另一个 `controls/fault` 对照把右端替换成固定的 `a*b`，丢掉了选择分支。

检查域为单模块、二态、固定宽度的组合 Verilog，包括连续赋值、算术、定宽转换和部分选择逻辑。解析器、位宽推导和规范化实现都属于可信代码。含时序逻辑、X/Z 或超出该语法子集的端点需要其他验证路径。可用 `--help` 查看分支数、项数、位宽及工作量等预算。

## 用共享的无解释函数抽象乘法

比较公式绑定两侧的同名输入，并断言至少一个输出位不同。具体查询保留 `bvmul`。抽象查询把两侧每个 W 位乘法统一替换为同一个二元函数 `shared_mul_W`，保留操作数顺序、位宽、扩展、截断及 mux。由于 W 位乘法是这个函数允许的一种解释，抽象查询返回 `unsat` 足以证明等价。抽象返回 `sat` 时，需要用具体算术或原 RTL 核实反例。

用 Z3 CLI 可直接重放三个自写例子的六份 SMT-LIB。安装了 Z3 并且 `z3` 在 PATH 中时，首条命令同时核对六个 RTL 检查和六个 SMT 结果。本次核验使用 Z3 4.13.0。

```sh
python3 -B check_examples.py --z3 z3
z3 mul_uf/commutativity/abstract.smt2
z3 mul_uf/commutativity/concrete.smt2
```

| 查询目录 | 具体算术 | 共享函数 | 两端比较的内容 |
| --- | --- | --- | --- |
| `controls/known_equal` | unsat | unsat | `s ? a*b : a*c` 与 `a*(s ? b : c)` |
| `controls/fault` | sat | sat | 右端固定为 `a*b`。取 `s=0, a=1, b=0, c=1`，左右输出分别为 1 和 0 |
| `commutativity` | unsat | sat | `a*b` 与 `b*a`。任意二元函数可以区分输入顺序，实际乘法满足交换律 |

研究另在 MutexShare-Case-Set 的两个合成设计上比较了共享步骤前后的全部输出。Case 1151 有 48 个输出位和 21 个不同的 16 位乘项，case 1214 有 24 个输出位和 7 个乘项。原实验给 Z3 4 秒，两组具体查询都超时，两组抽象查询均为 `unsat`。该结果覆盖共享步骤的输入图到输出图，端到端交付还需要源到输入图、输出图到映射网表的证据及独立的时序测量。结果表保留了两组查询各自的原始 SHA-256。[查询摘要与原哈希](../studies/sharing/data/uf_queries.csv) · [设计上游 MutexShare-Case-Set](https://github.com/tianchen5246/MutexShare-Case-Set)

若还想从具体公式重新生成抽象公式，下列命令在虚拟环境中安装研究所用的 Python 绑定，并输出可检查的 SMT-LIB。位置参数可换成上表三个自写例子的任一目录名。新产生的局部变量编号可能随序列化而改变。

```sh
python3 -m venv .venv
.venv/bin/python -m pip install z3-solver==4.13.0.0
.venv/bin/python -B mul_uf/rebuild.py controls/known_equal > rebuilt.smt2
.venv/bin/z3 rebuilt.smt2
```

## 文件出处与适配

下文源路径相对于原研究树的 `experiments/egraph_joint_20261127/`。逐个复制件的 SHA-256 见[原文件校验清单](original-files.sha256)。

| 发布路径 | 原研究路径或新增内容 |
| --- | --- |
| `polycheck/*.py` | 原研究目录下六个同名模块，均逐字节复制。本地模块同目录导入，六个摘要均与 `transfer_v17_20261203/implementation_freeze.json` 一致 |
| `mul_uf/controls/{known_equal,fault}/*` | `sharing_delivery_20261210/verification/mul-abstraction/controls/` 下对应的自写控制 RTL 和生成的具体、抽象 SMT2。四份 SMT2 均与该实验 `results.json` 中的公式摘要一致 |
| `mul_uf/rebuild.py` | 从同一实验的 `probe.py` 逐字摘出 `abstract(expr)`。新增的命令行读取随附的具体 SMT2，以 stdout 写出抽象查询。原实验还含 Yosys 导入、图核对、SMT 导出和计时 |
| `examples/*.v`、`mul_uf/commutativity/*.smt2`、`check_examples.py` | 为本发布编写的因式分解、位宽和交换律例子，以及通过公开 CLI 核对结果的脚本 |

原冻结清单 `implementation_freeze.json` 的 SHA-256 为 `e2945dfa637523ac221665544fb6c3783d50817683142ba47982a7d9fd1aef4a`。乘法实验源 `probe.py` 为 `3a82258e9c18a6f9a68ac5b2ce22d11f482f4f6c4c726b19cbe1d4d017a4e7d7`，`results.json` 为 `ef74efe9cd2c5d3a02800e41cb5aa67bfd6d87518c3f6d472e1e121b69a84e2b`。
