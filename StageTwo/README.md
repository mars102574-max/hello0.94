# Stage Two · Direct300

**9,400 runnable slices in 94 groups of 100.** The search programs are available. Full certification of the 9,400 slices and the aggregate proof remain open.

1. Download the [shared ZIP](https://github.com/mars102574-max/hello0.94/releases/download/direct300-v1.0.0/00-Direct300.zip) once. The [repository copy](00-Direct300.zip) uses Git LFS.
2. Choose one [slice by ID](windows/). For example, [S0001.zip](https://raw.githubusercontent.com/mars102574-max/hello0.94/main/StageTwo/windows/S0001-S0100/S0001.zip) and [S9400.zip](https://raw.githubusercontent.com/mars102574-max/hello0.94/main/StageTwo/windows/S9301-S9400/S9400.zip) are the first and last slices. Use **Download raw file** for a ZIP in the repository.
3. Verify the hashes against [COMMON.sha256](COMMON.sha256) and [WINDOWS.sha256](WINDOWS.sha256). Keep the two original ZIP names and place them side by side. See [AGENT.md](AGENT.md) for Docker setup, checkpointing and return files.

For bulk distribution, the [complete collection of 9,400 slice ZIPs](https://github.com/mars102574-max/hello0.94/releases/download/direct300-v1.0.0/Direct300-S0001-S9400.zip) includes a flat `slices/` directory and its own checksum list. The shared ZIP is separate.

**中文**　每位参与者领取一个公共包和自己编号的 ZIP。无需外部零点表。请先读 [操作说明](AGENT.md)，使用 [编号分组](windows/) 或 [高度清单](index.csv) 定位分片。分片程序已生成，整片数学证明的验证工作仍在进行。不要将单页试跑结果当成整片完成。

## Quick check

Use Linux x86-64, Python 3.10+ with python-flint 0.9.0, and the Stage Two toolchain, **Lean 4.34.1**, with Git and Lake for the pinned dependencies. The root toolchain and Stage One build remain unchanged. Alternatively, build the [Docker image](Dockerfile) as described in [AGENT.md](AGENT.md). Use a dedicated workspace with a 12 GiB memory cap. Check the two input files before running the shared ZIP.

```bash
python3 00-Direct300.zip S0001 --inspect
python3 00-Direct300.zip --doctor
python3 00-Direct300.zip S0001 --pages 1 --close-range
```

The third command checks **one page** with both Turing buffers. Without page limits, a slice can have hundreds of thousands of pages and require terabytes of storage. Test on a small range before committing a machine to a full slice. The working directory is persistent.

## Proof scope

The partition covers positive ordinates in (16,384, 32,200,000,000], targeting 109,451,924,791 zeros counted with multiplicity. Each ZIP contains the Lean search program, its slice-specific proof entry point and instructions. Page witnesses and the modules imported by the final theorem are generated during execution.

Lean selects points, scans for sign changes and bisects. FLINT uses 300-bit working precision to evaluate numerical signs and diagnostic counts at selected points. No list of ordinates is supplied. The numerical target is a radius of 2⁻¹⁰². Lean independently proves zero existence in wider rational intervals on a 2⁻²⁰ grid and checks containment, ordering and separation. It uses Turing bounds for completeness. **The tight numerical radius itself has not been independently proved in Lean.**

- All 9,400 [search entry points compiled](tests/entry-builds.csv). This checks the programs, without running their searches.
- The [two-page S0001 pilot](tests/S0001-pilot.log) closed the interval (16,384, 16,415] containing 39 zeros.
- The [S9400 last-page trial](tests/S9400-last-page.log) closed (32,199,999,984, 32,200,000,000] containing 56 zeros. It checked **one of 204,523 pages**, plus [two guard windows](tests/S9400-last-page.csv). The trial took 12 min 51 s. [Resource summary](tests/S9400-trial.json).
- A full-slice result requires `SLICE_OK` with the corresponding proof and file manifest. Combining results from untrusted machines requires rebuilding from trusted inputs.

The [worker source](source/) includes the search template, certificate emitter, Turing closure and packaging logic. The shared ZIP includes the pinned project library, proof sources and upstream license notices.
