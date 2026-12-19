import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0444

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1031798784, 1033895936]. -/
theorem ok :
    checkFast (trim 1033895936 ps) 3936 8
      1134480715506339733671 1134481608283585043526 22819889271588 22819894566518 p0444
      1136783194818540313726 1136784088820601172677 22822121780877 22822127079903 = true := by decide +kernel

end Psi094.Billion.Chunks.C0444
