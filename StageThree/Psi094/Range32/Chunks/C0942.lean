import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0942
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3049259008,3051356160]. -/
theorem ok :
    finalOK (runWide bank 1454 ⟨3352684734833251787956,3352686469008062749104,24011312510996,24011321746279,p0942,true⟩)
      3354988836581625062845 3354990571774341580667 24012068446590 24012077685969 = true := by decide +kernel

end Psi094.Range32.Chunks.C0942
