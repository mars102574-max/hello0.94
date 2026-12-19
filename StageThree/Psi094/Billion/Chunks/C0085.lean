import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0085

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (278921216, 281018368]. -/
theorem ok :
    checkFast (trim 281018368 ps) 1064 8
      306676869014861466135 306677371298083222710 21381586315901 21381590140367 p0085
      308984771208428410946 308985274772556806765 21389822394444 21389826223006 = true := by decide +kernel

end Psi094.Billion.Chunks.C0085
