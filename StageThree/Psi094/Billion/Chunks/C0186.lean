import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0186

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (490733568, 492830720]. -/
theorem ok :
    checkFast (trim 492830720 ps) 1872 8
      539573820878752868572 539574431705637370142 22002779378786 22002783616948 p0186
      541879055557965194122 541879667334359832682 22007468132800 22007472375058 = true := by decide +kernel

end Psi094.Billion.Chunks.C0186
