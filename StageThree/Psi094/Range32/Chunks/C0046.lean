import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0046
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1170210816,1172307968]. -/
theorem ok :
    finalOK (runWide bank 558 ⟨1286664347598036685174,1286665307367242316025,22958295937831,22958301503097,p0046,true⟩)
      1288971778291513453821 1288972738813446834268 22960264623382 22960270192744 = true := by decide +kernel

end Psi094.Range32.Chunks.C0046
