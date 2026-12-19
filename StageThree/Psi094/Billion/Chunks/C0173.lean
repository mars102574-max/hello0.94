import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0173

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (463470592, 465567744]. -/
theorem ok :
    checkFast (trim 465567744 ps) 1768 8
      509594754841056451104 509595353228596577852 21939933064456 21939937249370 p0173
      511899915020390592450 511900514373446552237 21944897006145 21944901195155 = true := by decide +kernel

end Psi094.Billion.Chunks.C0173
