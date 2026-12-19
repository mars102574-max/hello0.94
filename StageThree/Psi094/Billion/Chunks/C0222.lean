import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0222

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (566231040, 568328192]. -/
theorem ok :
    checkFast (trim 568328192 ps) 2160 8
      622573241640619685112 622573886133984618518 22160120345951 22160124731569 p0222
      624880654283543618883 624881299716991892209 22164185086192 22164189475906 = true := by decide +kernel

end Psi094.Billion.Chunks.C0222
