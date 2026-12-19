import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0295
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1692401664,1694498816]. -/
theorem ok :
    finalOK (runWide bank 807 ⟨1860818550188991882974,1860819700150638136562,23363976411378,23363982996549,p0295,true⟩)
      1863124314635904945238 1863125465383529635812 23365338034122 23365344623389 = true := by decide +kernel

end Psi094.Range32.Chunks.C0295
