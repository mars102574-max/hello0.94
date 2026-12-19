import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0215

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (551550976, 553648128]. -/
theorem ok :
    checkFast (trim 553648128 ps) 2104 8
      606432610983507583155 606433248881307079202 22131238470173 22131242827119 p0215
      608743691467396311838 608744330301886250854 22135411192836 22135415553878 = true := by decide +kernel

end Psi094.Billion.Chunks.C0215
