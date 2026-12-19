import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0231

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (585105408, 587202560]. -/
theorem ok :
    checkFast (trim 587202560 ps) 2232 8
      643326558547262044538 643327211452236130391 22196173119482 22196177541964 p0231
      645630503410648571169 645631157230879788030 22200106973830 22200111400408 = true := by decide +kernel

end Psi094.Billion.Chunks.C0231
