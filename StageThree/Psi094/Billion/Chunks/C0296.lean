import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0296

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (721420288, 723517440]. -/
theorem ok :
    checkFast (trim 723517440 ps) 2752 8
      793211813110002139730 793212527849587020376 22426443571074 22426448259796 p0296
      795521564486777735758 795522280307977658825 22429635186940 22429639879758 = true := by decide +kernel

end Psi094.Billion.Chunks.C0296
