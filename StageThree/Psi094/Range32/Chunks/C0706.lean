import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0706
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2554331136,2556428288]. -/
theorem ok :
    finalOK (runWide bank 1218 ⟨2808524797456287525561,2808526296626212230005,23816580507624,23816588776251,p0706,true⟩)
      2810834140525001523757 2810835640657227864181 23817482853957 23817491126680 = true := by decide +kernel

end Psi094.Range32.Chunks.C0706
