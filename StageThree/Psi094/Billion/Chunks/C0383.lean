import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0383

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (903872512, 905969664]. -/
theorem ok :
    checkFast (trim 905969664 ps) 3448 8
      993802155593264703611 993802965185970208421 22674346355340 22674351400414 p0383
      996108205525913291917 996109016594382633251 22676894469765 22676899518935 = true := by decide +kernel

end Psi094.Billion.Chunks.C0383
