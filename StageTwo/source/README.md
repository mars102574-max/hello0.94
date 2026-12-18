# Direct300 sources

This is a review copy of the runtime sources in `00-Direct300.zip`. The ZIP is the runnable entry and contains the library, dependency locks and integrity registry. The source folder alone does not contain that registry or all imported modules.

- [Search.lean.in](Search.lean.in) becomes a standalone search program by substituting the slice ID, boundaries, counts and page count from [index.csv](../index.csv). Each slice ZIP already contains this generated Lean file.
- [scan.py](scan.py) runs the Lean process. [emit.py](emit.py) constructs the checked endpoint modules, using [Bridge.lean](src/Batch9400/Bridge.lean) and fixed-point interpolation.
- [Guard.lean](src/DirectCertificate/Guard.lean) turns interval receipts and verified Turing integral calculations into endpoint inequalities. [combine.py](combine.py) emits the joins and final statements.
- [worker.py](worker.py) coordinates the modes and verifies checkpoints. [packages.py](packages.py) gives the exact two-source ZIP format.

Use a pinned toolchain and trusted module dependencies. Upstream licenses and notices are in the shared ZIP under `licenses/`.
