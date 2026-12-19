import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0247

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (618659840, 620756992]. -/
theorem ok :
    checkFast (trim 620756992 ps) 2360 8
      680226135753348914026 680226803397235637192 22257485783269 22257490271287 p0247
      682531821967497178874 682532490566867605895 22261206636175 22261211128289 = true := by decide +kernel

end Psi094.Billion.Chunks.C0247
