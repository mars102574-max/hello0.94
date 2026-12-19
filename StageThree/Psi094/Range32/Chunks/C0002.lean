import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0002
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1077936128,1080033280]. -/
theorem ok :
    finalOK (runWide bank 514 ⟨1185205601648653433843,1185206528282881847612,22867986859321,22867992244363,p0002,true⟩)
      1187511568528172728847 1187512495916024845442 22870123907280 22870129296418 = true := by decide +kernel

end Psi094.Range32.Chunks.C0002
