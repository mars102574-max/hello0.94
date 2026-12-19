import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0385

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (908066816, 910163968]. -/
theorem ok :
    checkFast (trim 910163968 ps) 3464 8
      998418486626300608316 998419299140339606025 22679436692583 22679441745849 p0385
      1000730478332802461579 1000731292025095455323 22681973050959 22681978108321 = true := by decide +kernel

end Psi094.Billion.Chunks.C0385
