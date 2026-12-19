import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0697
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2535456768,2537553920]. -/
theorem ok :
    finalOK (runWide bank 1209 ⟨2787765172585156613135,2787766663419101192817,23808425892028,23808434123791,p0697,true⟩)
      2790072253070585253561 2790073744834081088938 23809334952827 23809343188686 = true := by decide +kernel

end Psi094.Range32.Chunks.C0697
