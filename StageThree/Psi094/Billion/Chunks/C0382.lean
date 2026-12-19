import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0382

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (901775360, 903872512]. -/
theorem ok :
    checkFast (trim 903872512 ps) 3440 8
      991500884353173651790 991501692914535285665 22671792321928 22671797362906 p0382
      993802155593264703611 993802965185970208421 22674346355340 22674351400414 = true := by decide +kernel

end Psi094.Billion.Chunks.C0382
