import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0217

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (555745280, 557842432]. -/
theorem ok :
    checkFast (trim 557842432 ps) 2120 8
      611046610226467590728 611047250017609195264 22139568139484 22139572504622 p0217
      613350598937356361985 613351239692788829064 22143709429002 22143713798236 = true := by decide +kernel

end Psi094.Billion.Chunks.C0217
