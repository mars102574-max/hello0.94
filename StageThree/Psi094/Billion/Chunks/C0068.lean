import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0068

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (243269632, 245366784]. -/
theorem ok :
    checkFast (trim 245366784 ps) 928 8
      267477862136372741693 267478322862854957711 21231218308958 21231222063792 p0068
      269787708052144919766 269788171874868683585 21240656233051 21240659991981 = true := by decide +kernel

end Psi094.Billion.Chunks.C0068
