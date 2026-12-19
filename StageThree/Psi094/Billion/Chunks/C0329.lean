import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0329

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (790626304, 792723456]. -/
theorem ok :
    checkFast (trim 792723456 ps) 3016 8
      869303116519095199498 869303864985774657712 22527162649799 22527167473689 p0329
      871606802782324057058 871607552178904640108 22530075263217 22530080091203 = true := by decide +kernel

end Psi094.Billion.Chunks.C0329
