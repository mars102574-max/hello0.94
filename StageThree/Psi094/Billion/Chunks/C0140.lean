import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0140

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (394264576, 396361728]. -/
theorem ok :
    checkFast (trim 396361728 ps) 1504 8
      433501100328156930976 433501665663479644796 21762119299133 21762123348879 p0140
      435802774241781003116 435803340610223623543 21767952263959 21767956317801 = true := by decide +kernel

end Psi094.Billion.Chunks.C0140
