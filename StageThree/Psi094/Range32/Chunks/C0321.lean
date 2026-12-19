import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0321
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1746927616,1749024768]. -/
theorem ok :
    finalOK (runWide bank 833 ⟨1920770920019461129561,1920772090450226013166,23398841850599,23398848542266,p0321,true⟩)
      1923068856372528088745 1923070027591920418146 23400160999092 23400167694855 = true := by decide +kernel

end Psi094.Range32.Chunks.C0321
