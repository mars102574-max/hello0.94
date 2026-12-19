import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0713
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2569011200,2571108352]. -/
theorem ok :
    finalOK (runWide bank 1225 ⟨2824676220391195991863,2824677726090945588535,23822881435697,23822889732996,p0713,true⟩)
      2826984867770723739095 2826986374359644691826 23823778627852 23823786929247 = true := by decide +kernel

end Psi094.Range32.Chunks.C0713
