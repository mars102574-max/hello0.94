import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0327

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (786432000, 788529152]. -/
theorem ok :
    checkFast (trim 788529152 ps) 3000 8
      864687775282150523522 864688521532631740874 22521314173566 22521318989264 p0327
      866987136764410024195 866987884011276613849 22524242300313 22524247120107 = true := by decide +kernel

end Psi094.Billion.Chunks.C0327
