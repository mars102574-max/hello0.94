import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0638
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2411724800,2413821952]. -/
theorem ok :
    finalOK (runWide bank 1150 ⟨2651710659258322835923,2651712096020477647552,23753415662161,23753423652260,p0638,true⟩)
      2654012375847840276760 2654013813525984738024 23754371341626 23754379335821 = true := by decide +kernel

end Psi094.Range32.Chunks.C0638
