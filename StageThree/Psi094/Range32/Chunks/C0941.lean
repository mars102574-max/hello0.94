import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0941
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3047161856,3049259008]. -/
theorem ok :
    finalOK (runWide bank 1453 ⟨3350382110336616955590,3350383843313068042530,24010556055327,24010565286514,p0941,true⟩)
      3352684734833251787956 3352686469008062749104 24011312510996 24011321746279 = true := by decide +kernel

end Psi094.Range32.Chunks.C0941
