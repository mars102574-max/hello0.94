import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0069

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (245366784, 247463936]. -/
theorem ok :
    checkFast (trim 247463936 ps) 936 8
      269787708052144919766 269788171874868683585 21240656233051 21240659991981 p0069
      272090713081673390107 272091179264897885149 21250013833280 21250017596306 = true := by decide +kernel

end Psi094.Billion.Chunks.C0069
