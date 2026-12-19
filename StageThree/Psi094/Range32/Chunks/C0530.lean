import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0530
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2185232384,2187329536]. -/
theorem ok :
    finalOK (runWide bank 1042 ⟨2402681487774964948905,2402682829801650741718,23644982054622,23644989602353,p0530,true⟩)
      2404990034372763586748 2404991377264439662118 23646036740049 23646044291876 = true := by decide +kernel

end Psi094.Range32.Chunks.C0530
