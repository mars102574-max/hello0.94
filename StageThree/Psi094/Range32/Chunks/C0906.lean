import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0906
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2973761536,2975858688]. -/
theorem ok :
    finalOK (runWide bank 1418 ⟨3269684069820182228976,3269685766119807821520,23983746791738,23983755879565,p0906,true⟩)
      3271991211578912543089 3271992908986517748011 23984521912232 23984531004155 = true := by decide +kernel

end Psi094.Range32.Chunks.C0906
