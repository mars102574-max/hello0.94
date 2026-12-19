import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0443
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2002780160,2004877312]. -/
theorem ok :
    finalOK (runWide bank 955 ⟨2202076208357826085425,2202077477355238616681,23549120339150,23549127530529,p0443,true⟩)
      2204383289509310098992 2204384559336334657961 23550271055888 23550278251363 = true := by decide +kernel

end Psi094.Range32.Chunks.C0443
