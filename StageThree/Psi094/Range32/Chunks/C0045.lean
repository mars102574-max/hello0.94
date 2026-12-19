import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0045
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1168113664,1170210816]. -/
theorem ok :
    finalOK (runWide bank 557 ⟨1284355312829758069686,1284356271845705159927,22956323720993,22956329282163,p0045,true⟩)
      1286664347598036685174 1286665307367242316025 22958295937831 22958301503097 = true := by decide +kernel

end Psi094.Range32.Chunks.C0045
