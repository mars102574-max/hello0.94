import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0926
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3015704576,3017801728]. -/
theorem ok :
    finalOK (runWide bank 1438 ⟨3315794660625225688004,3315796377798569978552,23999146320045,23999155489792,p0926,true⟩)
      3318097607338266621589 3318099325578113980657 23999910663711 23999919837554 = true := by decide +kernel

end Psi094.Range32.Chunks.C0926
