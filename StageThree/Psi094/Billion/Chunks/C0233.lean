import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0233

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (589299712, 591396864]. -/
theorem ok :
    checkFast (trim 591396864 ps) 2248 8
      647935399950164030908 647936054671251959144 22204026803656 22204031234330 p0233
      650249048325526903970 650249703981549258051 22207932708608 22207937143378 = true := by decide +kernel

end Psi094.Billion.Chunks.C0233
