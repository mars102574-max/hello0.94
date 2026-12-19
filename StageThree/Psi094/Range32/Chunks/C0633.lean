import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0633
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2401239040,2403336192]. -/
theorem ok :
    finalOK (runWide bank 1145 ⟨2640182127053124298277,2640183559286735418290,23748624764997,23748632734616,p0633,true⟩)
      2642488295697786954950 2642489728846279991450 23749584615927 23749592589642 = true := by decide +kernel

end Psi094.Range32.Chunks.C0633
