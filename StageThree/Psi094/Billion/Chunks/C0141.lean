import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0141

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (396361728, 398458880]. -/
theorem ok :
    checkFast (trim 398458880 ps) 1512 8
      435802774241781003116 435803340610223623543 21767952263959 21767956317801 p0141
      438111747451767616578 438112314854922859455 21773754447648 21773758505586 = true := by decide +kernel

end Psi094.Billion.Chunks.C0141
