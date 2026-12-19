import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0069
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1218445312,1220542464]. -/
theorem ok :
    finalOK (runWide bank 581 ⟨1339687327400697589188,1339688304469944494810,23002707141180,23002712800654,p0069,true⟩)
      1342000988664063635506 1342001966488455413232 23004597959309 23004603622879 = true := by decide +kernel

end Psi094.Range32.Chunks.C0069
