# 从门级窗口到字级搜索与组合证明

这十七轮实验追踪同一个问题。RTL 重写产生的候选，在与确定性规则使用相同后端、满足相同时序要求并通过等价检查后，还能节省多少面积？早期实验测出了重映射和规则本身的贡献。后期实验又区分了源码可证、映射可证和实际可交付的面积。

## 研究沿革

| 轮次 | 实验与观测 |
|---|---|
| R1–R2 · 门级窗口 | R1 的 adder 和 router 中，联合提取、树提取和映射种子分别同为 243 LUT / 51 级、56 LUT / 5 级。R2 的 adder 窗口候选降到 241 LUT，router 的局部解为 54 LUT，整网 ABC `mfs2` 则为 45 LUT。加入多数门规则和关闭该规则的组打平。R2 主跑中 router 的部分局部求解未完成。 |
| R3–R4 · 提取器与重映射 | 扩大窗口后，R3 的 40 次联合 cut 求解全部超时并采用保底解。R4 改用直接选择 DAG 节点，审计核对了 90 个 worker。square 的后映射实验中，单独重映射、纯 MAJ 规则、ABC 窗口三组分别为 3894、3893、3892 LUT，均为 50 级。 |
| R5–R6 · 定宽字级重写 | R5 对 10 个电路生成了 53 条去重流程，23 条验证通过、28 条超时、2 条无效。R6 对原候选补做源码字级检查、原版至前端回写的桥接检查，以及候选下降网表至映射网表的同源 CEC。41 条候选满足这条组合证明链，结论依赖受信的 Yosys 下降语义。对共享 FIR8，直接综合为 213 LUT / 7 级，单遍提因为 84 / 7，字级等价搜索为 80 / 7。 |
| R7–R8 · 增强规则对照 | R7 的 8 位交错公因子例中，确定性多遍提因子与 E-graph 选中同一候选，均为 78 LUT / 6 级，直接综合为 115 / 6。R8 增加到达时间、跨输出规则和 ASAP7。MUX 例的库面积从 582.38352 降到 158.89284，得到这个结果的候选同时属于确定性同规则组和 E-graph 组。 |
| R9–R10 · 固定主集与双后端 | 以保存规则中间检查点的确定性多候选组 `rules_ckpt` 为对照。R10 给 R9 的 6 个样本补跑，合并后为 6 个家族 × 2 个位宽、160 条去重流程。详见下表。 |
| R11–R12 · 组合证明覆盖 | R11 有 24 个计划目标，22 个形成端点，16 个取得组合证明资格。R12 对同一批冻结网表中的 8 个目标复测，两种同源 CEC 都通过，单段在 8 个目标上均较快。六个旧超时目标因此可以用两种路线分别把历史覆盖补至 22/24。 |
| R13–R14 · 重复测量 | R13 对 22 个可用端点各重复 3 次。多项式检查链、SMT 链各通过 57/66 次，Direct CEC 为 0/66。按三次全过的计划目标计，分别为 14/24、13/24 和 0/24。固定 12 例中，热启动候选加规则基线与未热启动候选加同一基线相比，在零到达 LUT 面积上为 1 胜 11 平。R14 对 3 个固定电路的同源 CEC 配置诊断有 21/27 次通过，两个 64 位源码难例仍缺少证明。 |
| V15 · 从证明到交付 | 对 3 个固定 64 位源码对，多项式路线通过 18/18 次，原始 SMT 为 6/18，两种带预处理的 SMT 各为 0/18。以原版延迟为界，对 6 个电路—后端组合比较，组合路线相对 Direct CEC 仅在 color_matrix64/LUT6 增加一处严格面积改善，从 3732 LUT / 34 级降至 3725 / 33，节省 7 个 LUT（0.188%）。 |
| V16–V17 · 外部迁移 | V16 的 4 个外部家族只形成 2 对源码，144 次计划源码检查中 36 次执行并通过，108 次被准备阶段阻塞。V17 开发集有 5 个配置，冻结后的新留出集有 3 个模块。其中仅 I/Q 乘法模块形成端点，源码检查实际通过 36/36，按计划为 36/108。其多遍候选与回写版本相同。LUT6 为 1350 LUT / 15 级，ASAP7 为 312.741 库面积 / 1095.38 ps，两后端的候选均与原版打平。 |

各轮有不同样本和预算。源码检查、后端映射和相同端点的多次证明使用各自的分母。[各轮机器可读记录](milestones.json)

## 强基线比较

R9–R10 的面积策略以原版映射延迟为上限，要求候选面积严格下降，保留已经验证的原版作为保底。胜负按两组策略所选的面积、延迟依次比较。`zero` 使用零输入到达时间的候选池，ASAP7 的 `all` 合并预定的不同到达场景候选，统一在零外部到达下测量。LUT6 的面积与延迟分别以 LUT 数量和级数表示，ASAP7 使用库面积与 ABC 模型延迟（ps）。

| 后端与候选范围 | E-graph 胜 | 平 | 负 |
|---|---:|---:|---:|
| LUT6，zero | 4 | 5 | 3 |
| ASAP7，zero | 1 | 8 | 3 |
| ASAP7，all | 1 | 9 | 2 |

32 位分段二次多项式在同为 20 级时从规则基线的 1618 LUT 降到 1566 LUT。相同口径的 32 位可选 FIR 中，规则基线为 826 LUT / 18 级，E-graph 为 858 / 18。[12 例逐后端对照，36 行](v10_strict_area.csv)

V15 的六个目标都先证明原版可以交付。表中 `*_proved` 计同一候选三次证明的通过数，`*_selected_area_median` 对三次实际选择的交付面积取中位数。V17 另列开发与留出集，缺端点的面积、延迟留空。`*_selected_area_T10` 取源码上限 5 秒、证明阶段合计上限 10 秒时的交付结果，Direct 只计自己的 CEC。该列三次交付面积相同。开发集有三处严格改善，其中乘加的 ASIC 改善来自 SMT 组合路线，两处四抽头 FIR 改善也可由 SMT 交付。[V15 交付表](v15_delivery.csv) · [V17 开发与留出结果](v17_transfer.csv)

## 运行字级搜索

`word_search/` 收录 R5 的定宽位向量 IR 和原生 egglog 搜索、R7 的确定性多遍提因子、R8 的跨输出与到达时间规则、R9 的强基线 `rules_ckpt`，以及 R10 的共享 DAG 提取器。输入表达式按各自位宽截断，E-graph 候选带有可在快照中核验的成员关系。运算数量和代理深度用于挑选候选，映射结果见各轮数据表。

源码与测试取自冻结快照。R8 发布副本删去一条只加载旧项目目录的 `import schema`，原方法未调用这个门级模块。其余十个 Python 源文件与快照逐字节相同。

从仓库根目录运行以下命令。完整测试使用 Python 3.10 或以上版本，原生搜索依赖历史版本 `egglog==11.4.0`。多遍测试通过仓库中的字级检查器核对写出的 Verilog。

```bash
cd studies/history/word_search
python3 -m pip install 'egglog==11.4.0'
PYTHONPATH=../../../methods/polycheck python3 -B -m unittest -v test_word_ir_v5 test_word_egraph_v5 test_multipass_v7 test_baseline_v9 test_word_egraph_v10
```

运行环境只有标准库时，可以单独运行 IR、多遍提因子与 R9 确定性基线测试。

```bash
PYTHONPATH=../../../methods/polycheck python3 -B -m unittest -v test_word_ir_v5 test_multipass_v7 test_baseline_v9
```

下面的示例把同一个 3 位表达式 `a*c + b*c` 交给强规则基线和 R10 提取器。输出列出不同候选的乘法节点数量，可通过 `candidate["program"].write_verilog(path)` 导出 RTL。

```python
from test_word_egraph_v5 import fixture
from word_egraph_v5 import proxy
from word_egraph_v10 import optimize as egraph
from baseline_v9 import optimize as rules

program = fixture(3)
for method, optimize in [("rules_ckpt", rules), ("egraph", egraph)]:
    result = optimize(program)
    print(method, sorted({proxy(c["program"])["mul_nodes"] for c in result["candidates"]}))
```

## 来源与重建

[sources.csv](sources.csv) 给出每个提取文件使用的原始 CSV、JSON 或程序快照相对于 `egraph_joint_20261127/` 的路径与 SHA-256。掌握该实验归档时，从本目录运行以下命令，可以重新提取并逐字节核对表格、源码和清单。公开包内的搜索测试可以独立运行。历史综合与证明数值来自归档记录。

```bash
python3 -B rebuild.py "$EXPERIMENT_DIR"
```
