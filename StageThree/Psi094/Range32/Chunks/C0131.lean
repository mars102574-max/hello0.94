import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0131
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1348468736,1350565888]. -/
theorem ok :
    finalOK (runWide bank 643 ⟨1482656965289988897892,1482657989143513616177,23114190854137,23114196767563,p0131,true⟩)
      1484960615216212190076 1484961639825678258319 23115899494971 23115905412493 = true := by decide +kernel

end Psi094.Range32.Chunks.C0131
