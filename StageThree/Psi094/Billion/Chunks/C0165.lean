import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0165

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (446693376, 448790528]. -/
theorem ok :
    checkFast (trim 448790528 ps) 1704 8
      491147009512335502246 491147600094594683260 21899393498249 21899397650395 p0165
      493452268117517242885 493452859680193426647 21904543442967 21904547599209 = true := by decide +kernel

end Psi094.Billion.Chunks.C0165
