import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0886
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2931818496,2933915648]. -/
theorem ok :
    finalOK (runWide bank 1398 ⟨3223577242621495038988,3223578918060985360497,23968128512022,23968137517929,p0886,true⟩)
      3225883086185242211918 3225884762664978013025 23968914717583 23968923727586 = true := by decide +kernel

end Psi094.Range32.Chunks.C0886
