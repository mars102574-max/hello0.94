import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0087
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1256194048,1258291200]. -/
theorem ok :
    finalOK (runWide bank 599 ⟨1381188488288342695585,1381189478909900027876,23036254129122,23036259862324,p0087,true⟩)
      1383491640831685504395 1383492632205715495763 23038088175211 23038093912509 = true := by decide +kernel

end Psi094.Range32.Chunks.C0087
