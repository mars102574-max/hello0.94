import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0201
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1495269376,1497366528]. -/
theorem ok :
    finalOK (runWide bank 713 ⟨1644079034939406489897,1644080112071933232935,23227810584225,23227816784371,p0201,true⟩)
      1646386957117505548145 1646388035016933205697 23229351593338 23229357797580 = true := by decide +kernel

end Psi094.Range32.Chunks.C0201
