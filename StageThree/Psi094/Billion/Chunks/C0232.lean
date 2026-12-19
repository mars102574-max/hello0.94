import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0232

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (587202560, 589299712]. -/
theorem ok :
    checkFast (trim 589299712 ps) 2240 8
      645630503410648571169 645631157230879788030 22200106973830 22200111400408 p0232
      647935399950164030908 647936054671251959144 22204026803656 22204031234330 = true := by decide +kernel

end Psi094.Billion.Chunks.C0232
