import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0099
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1281359872,1283457024]. -/
theorem ok :
    finalOK (runWide bank 611 ⟨1408866932157489777215,1408867931825625974529,23058063313851,23058069096205,p0099,true⟩)
      1411172044331353853019 1411173044753331165531 23059861368728 23059867155178 = true := by decide +kernel

end Psi094.Range32.Chunks.C0099
