import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0444
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2004877312,2006974464]. -/
theorem ok :
    finalOK (runWide bank 956 ⟨2204383289509310098992,2204384559336334657961,23550271055888,23550278251363,p0444,true⟩)
      2206695405457180766878 2206696676115951408440 23551420569573 23551427769144 = true := by decide +kernel

end Psi094.Range32.Chunks.C0444
