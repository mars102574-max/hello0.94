import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0407

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (954204160, 956301312]. -/
theorem ok :
    checkFast (trim 956301312 ps) 3640 8
      1049150874816796616271 1049151715676230423767 22733928107626 22733933251004 p0407
      1051454898547424220859 1051455740506126504471 22736341963064 22736347110538 = true := by decide +kernel

end Psi094.Billion.Chunks.C0407
