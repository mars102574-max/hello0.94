import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0216

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (553648128, 555745280]. -/
theorem ok :
    checkFast (trim 555745280 ps) 2112 8
      608743691467396311838 608744330301886250854 22135411192836 22135415553878 p0216
      611046610226467590728 611047250017609195264 22139568139484 22139572504622 = true := by decide +kernel

end Psi094.Billion.Chunks.C0216
