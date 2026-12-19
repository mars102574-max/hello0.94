import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0265
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1629487104,1631584256]. -/
theorem ok :
    finalOK (runWide bank 777 ⟨1791641579902216797941,1791642706446380683427,23322323314000,23322329776291,p0265,true⟩)
      1793949895116686028750 1793951022438116181757 23323737475387 23323743941774 = true := by decide +kernel

end Psi094.Range32.Chunks.C0265
