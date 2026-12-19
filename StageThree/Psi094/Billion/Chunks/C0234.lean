import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0234

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (591396864, 593494016]. -/
theorem ok :
    checkFast (trim 593494016 ps) 2256 8
      650249048325526903970 650249703981549258051 22207932708608 22207937143378 p0234
      652550957503555987380 652551614059239850243 22211824787250 22211829226116 = true := by decide +kernel

end Psi094.Billion.Chunks.C0234
