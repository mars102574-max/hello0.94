import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0001
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1075838976,1077936128]. -/
theorem ok :
    finalOK (runWide bank 513 ⟨1182902594553227051626,1182903520434731852573,22865845649620,22865851030566,p0001,true⟩)
      1185205601648653433843 1185206528282881847612 22867986859321 22867992244363 = true := by decide +kernel

end Psi094.Range32.Chunks.C0001
