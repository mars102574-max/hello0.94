import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0354
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1816133632,1818230784]. -/
theorem ok :
    finalOK (runWide bank 866 ⟨1996872644343224562621,1996873841008337402012,23441559209842,23441566036677,p0354,true⟩)
      1999174011368155198677 1999175208825325163961 23442828119422 23442834950353 = true := by decide +kernel

end Psi094.Range32.Chunks.C0354
