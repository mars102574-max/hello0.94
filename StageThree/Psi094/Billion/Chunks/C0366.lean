import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0366

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (868220928, 870318080]. -/
theorem ok :
    checkFast (trim 870318080 ps) 3312 8
      954621067664512654915 954621857987317083263 22630099711881 22630104687323 p0366
      956928307464408197684 956929098895943046702 22632752332197 22632757311735 = true := by decide +kernel

end Psi094.Billion.Chunks.C0366
