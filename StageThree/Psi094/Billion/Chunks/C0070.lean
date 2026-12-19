import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0070

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (247463936, 249561088]. -/
theorem ok :
    checkFast (trim 249561088 ps) 944 8
      272090713081673390107 272091179264897885149 21250013833280 21250017596306 p0070
      274398319640879966542 274398789419629810775 21259292465280 21259296232402 = true := by decide +kernel

end Psi094.Billion.Chunks.C0070
