# 常数发现数据格式 v1

日期：2026-11-03。状态：数值实验流程和常量缩放证书已实现。目标公式证明和文献等级尚未接入。
范围：全新数据格式。不导入旧数据，不提供旧格式兼容层。
本文定义常数部分的数据格式。后续实现以本文为准。

## 1. 存储方式

SQLite 是运行数据的唯一正式存储。
每个研究工作区使用一个 `results/discovery.sqlite`，多个实验在库内区分。
JSON 用于人工维护的已知公式、导入和导出。JSONL 用于大批量交换。
YAML 只保存实验配置，不保存发现结果。
HTML、Markdown 和看板数据均从数据库生成，不作为正式记录。

大文件放在数据库旁的 `artifacts/sha256/` 中。
数据库保存文件摘要、字节数、媒体类型和相对路径。
代码快照、原始文献、长证明文件使用此方式。
备份时同时保存数据库及其引用的文件。
数据库路径不进入数学对象的身份。

## 2. 基础编码

| 数据 | 编码规则 |
| --- | --- |
| 文本 | UTF-8 |
| 时间 | UTC，固定到微秒，例如 `2026-11-03T01:02:03.000000Z` |
| 精确整数 | JSON 使用十进制字符串，例如 `"-123"`；禁止前导加号、前导零和负零 |
| 有理数 | `{"numerator":"1","denominator":"2"}`；约分，分母为正 |
| 多项式 | 按低次到高次保存整数字符串；去掉末尾零；零多项式为 `["0"]` |
| 高精度近似值 | 十进制字符串，附 working_dps；禁止经 Float64 转换 |
| 位数和深度 | JSON 整数；SQLite INTEGER；限定非负值和合理上限 |
| 相对残差、残差位数 | 十进制字符串；无法测量时为 null，并附原因 |
| 缺失值 | null；不使用空字符串或 NaN 代替 |
| 无穷及非有限值 | 不写入数值字段；保存状态和原因 |
| 布尔值 | JSON true/false；SQLite 用受约束的 0/1 |

每个 JSON 文件或 JSONL 记录都有 `format: "genesis.constants"` 和 `schema_version: 1`。
数据库用 `PRAGMA user_version` 保存结构版本。
对象内容另有 `definition_version: 1`，用于数学定义和摘要规则。
检查方法另有 rule_version。三种版本分别控制结构、对象身份和检查含义。

## 3. 三种数学对象

### 3.1 Formula：公式对象

Formula 定义一个可求值的对象，不声明它等于哪个常数。
v1 支持 expression 和 pcf 两种类型。

expression 保存核心解析器的规范文本，语法版本为 genesis-expr-v1。
用户输入另存于来源记录。不得调用 eval 或 Python exec 读取表达式。
规范文本只能按明确版本解析；禁止静默改写旧版本定义。

pcf 的定义为：

```text
x = b0 + a(1)/(b(1) + a(2)/(b(2) + ...))
```

字段为 b0、a、b。b0 是有理数，a 和 b 是整数多项式。
起始项号固定为 1，系数顺序固定为低次到高次。
特殊首项若无法写成该格式，则拒绝导入并保存原因。
之后如支持特殊首项，新增定义版本，不用可选字段暗改含义。

### 3.2 Candidate：候选关系

Candidate 是待检查的完整等式。它引用 Formula，并保存关系基底与整数系数。
一个 Formula 可用于多个 Candidate。一个 Candidate 可由多次运行发现。

关系统一写成 `sum(coefficients[i] * basis[i]) = 0`。
基底项使用以下受限结构：

- `{"op":"formula","id":"..."}`：引用公式。
- `{"op":"integer","value":"1"}`：整数常量。
- `{"op":"product","args":[...]}`：以上两类原子的乘积。

v1 不允许 product 嵌套。乘积因子排序，并合并整数因子。
常数的幂或函数用 expression Formula 表示。
PCF 的 Möbius 关系可用 `[x*c, x, c, 1]` 表达，无须专用系数格式。

规范化步骤固定为：整理每个基底项、合并相同项、去掉零系数、排序基底项、
约去系数公因子、令第一个非零系数为正。
全零关系被拒绝。系数与基底长度必须相同。
这些步骤只整理同一等式，不改变公式的值。
索引平移、PCF 缩放和收缩必须作为变换记录，不能混入身份规则。

### 3.3 Relation：有证据的关系

Candidate 本身没有证据等级。
取得证据后新增 Relation，引用该 Candidate，并记录唯一的当前等级。
等级仍是 PLAN 规定的 numeric、known、proved、checked。
每次等级变化追加事件，引用支持本次变化的证据。
不得仅凭字段名或索引命中升级等级。

失败候选仍保留在 candidates 中。它不会因写入数据库自动成为 numeric。
低位数的 numeric 可以保存，但不能进入强数值结果报告。
当前等级与证据附件分别展示，checked 不代表数学命题已证明。

## 4. 表结构与关联

表名和字段使用 snake_case。必需关联使用外键。
每个连接启用 foreign_keys。使用事务保存一项检查及其各次测量。

| 表 | 关键字段及用途 |
| --- | --- |
| runs | id、config_json、config_hash、code_artifact_id、lock_hash、status、started_at、finished_at；保存一次实验 |
| tasks | id、run_id、task_key、generator、generator_version、parameters_json、status；保存可恢复任务 |
| task_attempts | id、task_id、attempt、status、cpu_seconds、elapsed_seconds、error_code、error_message；追加执行尝试 |
| formulas | id、kind、definition_version、definition_json、created_at；保存不可变公式 |
| candidates | id、definition_version、statement_json、created_at；保存不可变关系定义 |
| candidate_formulas | candidate_id、formula_id；保存可查询的公式引用，随候选在同一事务写入 |
| origins | id、candidate_id、run_id、task_id、origin_key、source_id、input_json；保存每个发现或导入来源 |
| numeric_checks | id、candidate_id、run_id、rule、rule_version、policy_json、status、reason_code、created_at；保存一次完整复核 |
| numeric_measurements | check_id、ordinal、requested_dps、working_dps、residual、residual_digits、digits_kind、status、reason_code；保存每个精度档位 |
| evaluations | check_id、ordinal、formula_id、value_text、working_dps、depth、diagnostics_json、status；保存每个档位的求值记录 |
| relations | candidate_id、level、evidence_event_id、updated_at；保存当前等级 |
| evidence_events | id、candidate_id、level、evidence_id、created_at；保存等级历史 |
| evidence | id、candidate_id、kind、numeric_check_id、source_id、details_json、artifact_id、replay_status；保存证据附件 |
| transformations | id、input_formula_id、output_formula_id、method、method_version、parameters_json、conditions_json、certificate_artifact_id、replay_status；保存精确变换 |
| sources | id、kind、title、url、accessed_at、artifact_id；保存文献或数据库来源 |
| artifacts | id、relative_path、media_type、byte_size；保存按摘要定位的文件 |

所有记录附必要的 created_at。表中 JSON 字段须通过版本化类型校验。
JSON 用于结构不同的定义、配置和方法详情。
关联、状态、等级和常用筛选字段使用独立列，不能只藏在 payload 中。

evidence.kind 限于 numeric、known_match、proof、literature_review。
numeric 引用 numeric_checks；known_match 保存来源条目、参数、起始约定和变换链；
proof 保存命题、证明方法和重放记录；literature_review 保存逐项查询、覆盖范围和结论。
附件可支持多个事实，但当前 Relation 只能有一个等级。
写入服务检查证据所属候选及其是否满足该等级要求。

外键不做级联删除。候选、检查、证据及来源采用追加方式保存。
任务状态和关系当前等级可更新，更新时须追加历史。
raw 发现可先写成任务产物；只有冻结整数系数后才创建 Candidate。
Float64 筛选结果不能写成 numeric_checks 的高精度通过记录。

## 5. 标识、去重和排序

Formula、Candidate 和 Artifact 使用内容标识：`sha256:<64位小写十六进制>`。
数学对象的摘要输入为对象类型、definition_version 和规范定义。
不包括时间、显示名称、运行、来源、等级及检查结果。
规范 JSON 使用键排序、UTF-8、无额外空白，禁止浮点数和重复键。
数组顺序按对象定义保留。规范表达式的打印规则属于定义版本。
摘要相同的对象再核对完整定义，不允许不同定义静默覆盖。

Run、检查、证据及其他事件使用 UUID4。任务 task_key 由生成器版本和参数摘要产生。
同一 run 内 task_key 唯一；task_attempts 的 task_id、attempt 组合唯一。
Origin 的 origin_key 由产生位置确定；candidate_id、origin_key 组合唯一。
重复导入同一来源不重复写入，不同来源发现同一候选仍须保留。
排序始终指定 created_at 和 id，不依赖 SQLite 默认顺序。

## 6. 数值检查字段的含义

每次复核冻结 Candidate，按 200 和 400 位档位重新求值。
policy_json 保存实际门槛、保护位规则和最大深度，不能只写“默认”。
requested_dps 是档位要求，working_dps 是实际计算精度。
residual_digits 是本次测量，不能从 requested_dps 复制。
digits_kind 当前只产生 measured。lower_bound 保留给后续有明确误差界的方法。
未获得测量时，残差、位数和 digits_kind 均为 null。
规则 v1 每档最多求值两次，默认增加 30、60 位保护位。
规则 v2 在残差仍舍入为零时，继续增加至 90、120 位保护位。
测得非零残差后，按实际残差判断是否达到原档位要求。
四次求值仍为零则记 inconclusive，不保存 Infinity，也不虚报位数下界。
位数不足时仍最多求值两次。200、400 位门槛保持不变。
规则 v3 保留规则 v2 的门槛和保护位重试。
连分数求值同时比较深度 N/2、N-1 和 N 的收敛分数。
此处收敛分数指连分数在指定深度截断后的有理数。
正的常系数连分数另存精确有理数区间，包住其极限。
保存前使用整数运算向外舍入端点，限制记录大小。
该区间不包括候选关系其余计算的舍入误差，不能代替完整数值复核。
其他族仍无严格误差界。
旧规则检查历史保留。新检查使用 rule_version=3。

每个档位有独立的 passed、failed、inconclusive 状态及原因。
整体状态：有 failed 则 failed；无 failed 但有 inconclusive 则 inconclusive；全部通过才 passed。
未计算的后续档位也有记录，原因是未执行，不能当作通过。
checks 的整体状态由其测量记录在事务中生成。
PCF 截断吻合只记为收敛诊断，不写成严格误差界。
复核重放始终重新求值，evaluations 只作为审查记录，不替代新求值。

## 7. JSON 交换格式

小批量导出使用一个文件：

```json
{
  "format": "genesis.constants",
  "schema_version": 1,
  "records": []
}
```

每条 record 为 `{"type":"formula","data":{...}}`。
type 使用第 4 节表名的单数形式；表名 numeric_measurements 对应 numeric_measurement。
data 的字段、标识和关联与数据库一致，JSON 字段直接展开为对象，不二次编码为字符串。

大批量导出使用 JSONL。每行保存 format、schema_version、type 和 data。
两种格式使用同一对象定义，不增加另一套结果字段。
导出包含选定对象的全部引用及文件清单。
只导出候选时可不包含运行历史，但所有保留的外键必须能解析。
独立导入已知公式时，创建一次 import Run 并记录输入文件摘要。

导入先检查版本、类型、摘要、外键和数值编码，再在事务中写入。
未知版本直接拒绝；无效记录返回定位与原因。
数学定义相同则复用对象。检查和来源的标识冲突且内容不同时拒绝。
报告可采用便于阅读的字段，但不能再次导入成正式数据。

### 7.1 PCF 定义示例

以下是 formula 的 definition_json，不含自动计算的 id：

```json
{
  "kind": "pcf",
  "definition_version": 1,
  "b0": {"numerator": "0", "denominator": "1"},
  "a": ["1"],
  "b": ["1"]
}
```

它定义 `x = 1/(1 + 1/(1 + ...))`。
另一个 expression Formula 定义 phi。
候选关系可写成 `x - phi + 1 = 0`。
200 位、400 位复核分别新增 measurement。
再次复核新增 check，不改写第一次的结果。
本例未附实际测量，不能直接标记为 numeric。

## 8. 第一阶段实现范围

先实现公式、候选、来源、运行、数值检查、关系及 JSON 导入导出。
证据、文献、文件和变换沿用本文定义，按流程需要逐项接入。
未实现的证据类型须返回不支持，不能据此授予等级。
只读看板和命令行共用查询服务。
所有写入共用存储服务，服务负责类型、身份、外键及等级检查。

验收包括：大整数和高精度数值无损往返、候选稳定去重、多来源保留、
多次检查保留、失败记录保留、非法等级更新拒绝、事务中断不留半条检查、
JSON 与 JSONL 导入导出一致、未知版本及悬空引用拒绝。
本设计不修改现有数据库，也不执行旧文件删除。


## 9. 当前接口与边界

`genesis run`、`verify`、`report`、`import`、`export` 和 `dashboard` 使用同一存储服务。
`known` 记录词典中的可能匹配，包含参数范围和源文件摘要。
当前只允许数值检查通过后授予 numeric。其他等级更新明确返回不支持。

导出包含整个工作区及所有引用的附件。附件放在交换文件旁的 artifacts/sha256/。
导入接收无序记录，并先校验引用文件。重复导入同一完整数据包不增加记录。
单独公式或候选文件的导入会建立一次 import 运行，保存输入文件摘要。
不支持不同运行状态之间的增量合并；同一事件标识内容冲突时拒绝导入。

运行状态为 pending、running、completed、interrupted、budget_exhausted 或 failed。
任务状态为 pending、running、completed 或 failed。
重试追加 task_attempt，不覆盖上一次尝试。恢复不重置累计预算。
报告中的 strong_numeric 由最近一次完整检查生成。
报告中的 digits 来自该次 400 位档位的实际残差测量。
完整历史仍保留，包括最近一次失败前已有的证据等级。

## 10. 常量缩放证书与恢复条件

当前支持 `pcf_constant_scaling`，方法版本为 1。
设输入公式为 x，输出公式为 y，缩放因子为非零有理数 d。
重放逐项检查 `a_out=d^2*a_in` 和 `b_out=d*b_in`。
值映射为 `y=d*x+offset`，其中 `offset=b0_out-d*b0_in`。
所有检查使用精确有理数。零分母的位置在变换前后相同。
证书证明每个有限收敛分数的映射。
输入有有限极限时，输出有按同一映射得到的极限。
证书本身不证明收敛，也不证明公式等于目标常数。

`parameters_json` 保存完整证书，包含公式标识、方法版本、d 和 offset。
`conditions_json` 固定为 `{"input_finite_limit":"required","scale_nonzero":true}`。
证书的规范 JSON 同时保存为按内容摘要定位的附件。
写入和导入均重放系数恒等式、值映射及附件摘要。
其他方法不能写入 `replay_status=passed`。
该变换记录不授予 known 或 proved，不改变候选关系的等级。

Python 接口要求先保存两个 Formula：

```python
from fractions import Fraction

from genesis.domains.constants.models import PCF, formula_record
from genesis.domains.constants.repository import Repository

with Repository("results/scaling/discovery.sqlite") as repo:
    source = formula_record(PCF(a=["1"], b=["1"]))
    target = formula_record(PCF(a=["4"], b=["2"]))
    repo.store.put("formula", source)
    repo.store.put("formula", target)
    transformation_id = repo.save_scaling(source["id"], target["id"], Fraction(2))
```

数值复核内部使用 Measurement 和 EvaluationRecord 类型。
只有存储边界将它们转成记录字典。交换字段保持不变。
未完成的档位不能携带实测残差或位数。

新运行的 `config_json.resume_identity` 保存版本 1 和源代码摘要。
摘要覆盖 src、pyproject.toml、uv.lock 和 .python-version 的路径及内容。
完整代码附件仍保留全部 configs 文件。
恢复使用数据库内冻结的实验配置。
无关配置文件的新增或修改不阻止恢复。
源代码、构建文件、依赖环境、检查规则或所选配置变化仍阻止恢复。
没有 resume_identity 的旧运行仍使用完整附件摘要比较。
