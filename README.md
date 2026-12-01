# 微型安全执行清单的证明携带型检查器

一个用 Windows Go 标准库实现的证书检查器。构建门禁收到两份互相独立的产物：

* **清单 (manifest)**：有限、连续编号的指令列表，只有四种指令——
  `assign`（赋值）、`tag`（合成值标记）、`branch`（条件转移）、
  `publish`（公开写出）。
* **安全证书 (certificate)**：由另一个组件生成，**视为不可信**。它提供逐块
  不变量、循环断点、公开点声明和路径剪裁声明。证书里的每一句话都是待检查的
  **主张**，检查器从不把它当作事实。

检查器在不信任任何证书文本的前提下，重建并验证整条安全链：

1. **INIT** —— 入口块的不变量必须由「对所有输入成立」的初态蕴含；
2. **TRANSFER** —— 对每条控制流边 `P -g-> Q`，仅假设 P 的不变量、执行 P、
   按守卫精化后，结果必须蕴含 Q 的状态（循环头则蕴含其断点）；
3. **HEADER** —— 循环头的断点必须蕴含该头的不变量，从而把归纳得到的断点
   传递给下游；
4. **PUBLISH** —— 每个可达公开点，仅假设该块不变量，被写出信号的标签集必须
   与受限标签集**不相交**。

每一步都是「单块、单边、可独立复核」的义务 (obligation)，失败时报告**第一条
可独立复核的义务**，并用 `omitted` / `refuted` / `blocked` 区分：

* **certificate-omission**（证书遗漏）：证明所需的某条主张缺失，门禁不能放行，
  但没有做出错误断言；
* **safety-violation**（违反安全）：已做出的某条断言为假，或经与证书无关的
  独立遍历发现公开点确实带有受限标签。

## 双重防线

除上述「证书义务」外，检查器还运行一个**完全忽略证书**的独立前向抽象遍历
（`oracle.go`）。它是可靠的、必然终止的（标签格有限 + 循环头加宽），并且即使
证书保持沉默也能发现真实泄漏。两份分析互为交叉校验：

* 证书证明安全时，独立遍历不得看到泄漏；
* 独立遍历看到泄漏时，即使证书什么都没说，也判为**违反安全**，并优先于遗漏
  报告（真实泄漏优先于证书不全）。

## 规模、同名变量与测量

`scale.go` 生成一条由多道**同类共享子过程**组成的程序链。每个 handler 是独立
的子过程，各自声明**同名**的局部变量 `i`、`t`；不同位置的同名变量是不同的
变量（`handler0.i` 与 `handler1.i` 互不相干）。局部变量按过程作用域解析，跨过程
引用会被拒绝。

对证书更正后**实际重新证明的节点数**可测量（`ReproofAfterCorrection`）：先用
旧证书预热「成功证明缓存」，再用更正后的证书复核，统计复用 vs 重证。只有成功
的结论进入缓存，因此旧证书中失败或缺失的节点必然重证。典型的单 handler 更正：

```
handlers= 2: cacheable= 20 reused= 10 reproved= 10 (reprove fraction 50%)
handlers= 4: cacheable= 38 reused= 27 reproved= 11 (reprove fraction 29%)
handlers= 8: cacheable= 74 reused= 63 reproved= 11 (reprove fraction 15%)
handlers=16: cacheable=146 reused=135 reproved= 11 (reprove fraction  8%)
```

重证节点数恒定（≈11），总节点随规模增长，故复用率随规模上升——更正的影响是
局部的。

## 小程序与独立遍历对照

`interp.go` 提供具体解释器与穷举驱动。测试用它对「快照内所有小范围输入」做
穷举执行，验证核心性质：

> 若 `Check` 返回 `ok`，则任何允许输入的具体执行都不会在公开点写出受限标签。

并对照检查错误循环摘要、不同位置的同名变量、路径剪裁恰好合法（`hot` 边在
不变量下确实不可达才允许裁剪；裁剪仍存活的边会被拒绝）。

## 运行

```sh
go test ./...                              # 全部测试（含可靠性穷举）
go run ./cmd/gate examples                 # 检查内置示例：安全/错误摘要/同名变量/裁剪
go run ./cmd/gate examples -emit DIR       # 导出示例 JSON
go run ./cmd/gate check -manifest m.json -cert c.json [-json]
go run ./cmd/gate scale -handlers 8 -bound 4 -omit 2 -correct -json
go run ./cmd/gate scale -handlers 8 -bound 4 -leak 3          # 注入受限标签
```

退出码：`0` 通过；`1` 未通过（遗漏或违反安全）；`2` 用法/输入错误。

## 代码结构

| 文件 | 职责 |
| --- | --- |
| `gate/manifest.go` | 清单/证书数据模型；严格 JSON 解码（拒绝未知字段、重复键、尾随数据） |
| `gate/domain.go` | 区间 + 标签有限集抽象域（饱和算术，sound） |
| `gate/program.go` | 清单校验、过程作用域解析、CFG、抽象转移 |
| `gate/checker.go` | 证书检查器：义务、失效定位、遗漏/违反分类、证明缓存 |
| `gate/oracle.go` | 忽略证书的独立前向遍历（第二意见） |
| `gate/interp.go` | 具体解释器与穷举可靠性校验 |
| `gate/scale.go` | 共享子过程规模程序、重证测量 |
| `gate/build.go` / `fixtures.go` / `examples.go` | 构造 DSL 与内置示例 |
| `gate/cli.go` / `cmd/gate` | 命令行入口 |

`fixture.json` 与根目录的 `fixture_test.go` 是仓库提供的公开输入检查，保持不动。
