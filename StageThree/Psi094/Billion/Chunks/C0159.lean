import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0159

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (434110464, 436207616]. -/
theorem ok :
    checkFast (trim 436207616 ps) 1656 8
      477305835366711065821 477306420030030151978 21867976754970 21867980882540 p0159
      479611567443565486811 479612153093931314058 21873275614064 21873279745730 = true := by decide +kernel

end Psi094.Billion.Chunks.C0159
