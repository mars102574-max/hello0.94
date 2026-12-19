import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0166

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (448790528, 450887680]. -/
theorem ok :
    checkFast (trim 450887680 ps) 1712 8
      493452268117517242885 493452859680193426647 21904543442967 21904547599209 p0166
      495757048732029904268 495757641271170652153 21909669378434 21909673538772 = true := by decide +kernel

end Psi094.Billion.Chunks.C0166
