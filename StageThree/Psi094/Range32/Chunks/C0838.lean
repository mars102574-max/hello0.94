import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0838
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2831155200,2833252352]. -/
theorem ok :
    finalOK (runWide bank 1350 ⟨3112896176145989303170,3112897802997586680759,23929713827476,23929722636775,p0838,true⟩)
      3115198421271588967029 3115200049047390947824 23930527976767 23930536790162 = true := by decide +kernel

end Psi094.Range32.Chunks.C0838
