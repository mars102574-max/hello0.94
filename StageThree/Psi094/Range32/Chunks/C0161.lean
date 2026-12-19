import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0161
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1411383296,1413480448]. -/
theorem ok :
    finalOK (runWide bank 673 ⟨1551820511805646305275,1551821558421819077041,23164329179675,23164335215981,p0161,true⟩)
      1554130134779011428209 1554131182156796573271 23165961711542 23165967751944 = true := by decide +kernel

end Psi094.Range32.Chunks.C0161
