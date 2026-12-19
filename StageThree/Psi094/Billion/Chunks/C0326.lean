import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0326

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (784334848, 786432000]. -/
theorem ok :
    checkFast (trim 786432000 ps) 2992 8
      862376214456877026422 862376959708767028643 22518378228022 22518383039624 p0326
      864687775282150523522 864688521532631740874 22521314173566 22521318989264 = true := by decide +kernel

end Psi094.Billion.Chunks.C0326
