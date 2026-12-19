import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0160

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (436207616, 438304768]. -/
theorem ok :
    checkFast (trim 438304768 ps) 1664 8
      479611567443565486811 479612153093931314058 21873275614064 21873279745730 p0160
      481917966401222792189 481918553039908487805 21878549058730 21878553194492 = true := by decide +kernel

end Psi094.Billion.Chunks.C0160
