import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0170

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (457179136, 459276288]. -/
theorem ok :
    checkFast (trim 459276288 ps) 1744 8
      502679175557412671146 502679771023334544973 21924905342065 21924909514691 p0170
      504982256664899377694 504982853099897095686 21929937438784 21929941615506 = true := by decide +kernel

end Psi094.Billion.Chunks.C0170
