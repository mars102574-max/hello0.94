import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0067

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (241172480, 243269632]. -/
theorem ok :
    checkFast (trim 243269632 ps) 920 8
      265176510673465769974 265176968903553522160 21221698670494 21221702421232 p0067
      267477862136372741693 267478322862854957711 21231218308958 21231222063792 = true := by decide +kernel

end Psi094.Billion.Chunks.C0067
