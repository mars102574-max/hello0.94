import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0086

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (281018368, 283115520]. -/
theorem ok :
    checkFast (trim 283115520 ps) 1072 8
      308984771208428410946 308985274772556806765 21389822394444 21389826223006 p0086
      311291239674791895683 311291744599525327581 21397997237715 21398001070373 = true := by decide +kernel

end Psi094.Billion.Chunks.C0086
