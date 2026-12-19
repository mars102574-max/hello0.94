import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0719
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2581594112,2583691264]. -/
theorem ok :
    finalOK (runWide bank 1231 ⟨2838516850484041618731,2838518361718454604542,23828253639813,23828261961688,p0719,true⟩)
      2840823051527855923833 2840824563677582829253 23829146460739 23829154786710 = true := by decide +kernel

end Psi094.Range32.Chunks.C0719
