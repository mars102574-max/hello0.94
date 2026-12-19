import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0266
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1631584256,1633681408]. -/
theorem ok :
    finalOK (runWide bank 778 ⟨1793949895116686028750,1793951022438116181757,23323737475387,23323743941774,p0266,true⟩)
      1796261370814298069832 1796262498913441261981 23325149820250 23325156290733 = true := by decide +kernel

end Psi094.Range32.Chunks.C0266
