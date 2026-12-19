import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0230

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (583008256, 585105408]. -/
theorem ok :
    checkFast (trim 585105408 ps) 2224 8
      641023133815705267982 641023785805706008074 22192225139905 22192229558291 p0230
      643326558547262044538 643327211452236130391 22196173119482 22196177541964 = true := by decide +kernel

end Psi094.Billion.Chunks.C0230
