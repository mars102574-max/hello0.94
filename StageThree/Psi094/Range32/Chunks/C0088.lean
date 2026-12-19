import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0088
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1258291200,1260388352]. -/
theorem ok :
    finalOK (runWide bank 600 ⟨1383491640831685504395,1383492632205715495763,23038088175211,23038093912509,p0088,true⟩)
      1385800736369729753496 1385801728498209087474 23039919167090 23039924908484 = true := by decide +kernel

end Psi094.Range32.Chunks.C0088
