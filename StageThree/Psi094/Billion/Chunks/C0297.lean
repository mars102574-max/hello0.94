import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0297

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (723517440, 725614592]. -/
theorem ok :
    checkFast (trim 725614592 ps) 2760 8
      795521564486777735758 795522280307977658825 22429635186940 22429639879758 p0297
      797828380389723748417 797829097154195084127 22432817565092 22432822262006 = true := by decide +kernel

end Psi094.Billion.Chunks.C0297
