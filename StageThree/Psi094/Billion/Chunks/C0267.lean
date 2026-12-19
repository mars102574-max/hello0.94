import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0267

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (660602880, 662700032]. -/
theorem ok :
    checkFast (trim 662700032 ps) 2520 8
      726345236069285608703 726345922551315626630 22329610719399 22329615289337 p0267
      728655258014946661699 728655945438045935024 22333095701415 22333100275449 = true := by decide +kernel

end Psi094.Billion.Chunks.C0267
