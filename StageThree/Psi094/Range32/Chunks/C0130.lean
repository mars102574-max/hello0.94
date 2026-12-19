import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0130
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1346371584,1348468736]. -/
theorem ok :
    finalOK (runWide bank 642 ⟨1480345146570689645374,1480346169665582946407,23112479553928,23112485463258,p0130,true⟩)
      1482656965289988897892 1482657989143513616177 23114190854137 23114196767563 = true := by decide +kernel

end Psi094.Range32.Chunks.C0130
