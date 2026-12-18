# Direct300 · 无零点表版

每台机器领取一次 `00-Direct300.zip` 和分配的一份 `Sxxxx.zip`。只用本版的两个文件。旧的同名分片不能混用。不要另行下载零点表或提供候选坐标。公共包包含证明库、控制程序和 Dockerfile。先根据分发人提供的两个 SHA-256 核对下载。下文把 S0001 换成实际编号。

## 运行

建议 Linux x86-64 或 x64 Windows 的 WSL2。确保工作目录可写，长任务使用持久会话。推荐用 Docker。先用以下命令配置环境。

```bash
set -euo pipefail
id=S0001
sha256sum 00-Direct300.zip "$id.zip"
unzip -p 00-Direct300.zip Dockerfile | docker build -t psi-direct300:1 -
mkdir -p .worker-home
runner=(docker run --rm --init -i --memory=12g --memory-swap=12g
  --user "$(id -u):$(id -g)" -e HOME=/job/.worker-home
  --mount "type=bind,src=$PWD,dst=/job" -w /job psi-direct300:1)
"${runner[@]}" python3 00-Direct300.zip "$id" --inspect
"${runner[@]}" python3 00-Direct300.zip --doctor
```

容器内安装 Python、python-flint 0.9.0、Git、Lean 4.34.1 和 Lake。首次下载锁定依赖需要网络。已有同版环境时可将 runner 设为 `runner=(systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 --)`。已有匹配的 Lake 工程可加 `--deps /path/to/project --offline`。在 Docker 中须把依赖目录挂到相应容器路径，权限要与用户匹配。

默认 8 路数值计算，轻量 Lean 步骤最多 8 路，重型证明串行。建议主机至少 16 GiB 内存，给整个任务设置 12 GiB 上限，不限制 CPU 核数。先检查小范围的运行时间和磁盘占用。

```bash
# 一页测试。加入 --close-range 将为这段单独生成两侧保护区和图灵计数证明
"${runner[@]}" python3 00-Direct300.zip "$id" --pages 1 --close-range 2>&1 | tee -a "$id.log"
# 整片运行，保留同目录进度
"${runner[@]}" python3 00-Direct300.zip "$id" 2>&1 | tee -a "$id.log"
```

- `--coordinates` 只搜索并输出窄区间数据和 Lean 数据模块。单独运行分片内的 `lean --run S0001.lean --full` 也只能产生候选。
- `--emit` 生成数学证明源码，供只需源码的任务使用。该模式仍由 Lean 执行候选搜索，不进行数学证明编译。
- `--start-page 10 --pages 2` 处理从 0 开始编号的第 10、11 页。保留 Direct300 目录，重复同一命令复用检查通过的断点。切换到全片时去掉页数限制。
- 内存紧张时使用 `--jobs 4` 或 `--jobs 1`。同一个工作目录只能有一个写进程。若单个证明模块仍超限、达到磁盘保护线、查到不确定符号或无法分离的区间，保存断点并报告具体页与首条错误。不要改定理、跳过零点或修改成功标记。

## 验收

每片约有一千多万个零点和数十万页，完整展开可能需要 TB 级磁盘和很长时间。不要把一页通过当成整片成功。零点位置选择、网格加密和二分都由 Lean 执行。FLINT 在 300 位工作精度下计算指定位置的 Hardy Z 符号及数值计数。计数仅用于拒绝漏点与错位。若网格加密后仍不吻合，程序停止。没有按序号查询零点的步骤。

目标数值半径为 ±2⁻¹⁰²。Lean 内核另行验证较宽的 Q20 区间逐个有根、相互分离，并检查窄区间的包含关系。两侧图灵积分证明完整性。窄区间本身的变号仍属数值验证。阶段三的振荡和与误差条件需另外证明。

交回整片必须有 `SLICE_OK`、`success.json` 和同编号的 SHA-256 清单。输入检查、搜索、`PARTIAL_OK`、`RANGE_PROOF_OK`、`SOURCE_OK` 都不能代替该条件。进入程序打印的 `Direct300/<版本>/results/Sxxxx/`，执行 `sha256sum -c Sxxxx.sha256`。保留清单中所有普通文件的路径，并附清单及 success.json。不要跟随符号链接，不附公共库或主机信息。未指定传输路径时给出已验证结果的本地路径。
