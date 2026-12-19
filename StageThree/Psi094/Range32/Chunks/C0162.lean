import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0162
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1413480448,1415577600]. -/
theorem ok :
    finalOK (runWide bank 674 ⟨1554130134779011428209,1554131182156796573271,23165961711542,23165967751944,p0162,true⟩)
      1556436920240489902688 1556437968378706133914 23167591823042 23167597867540 = true := by decide +kernel

end Psi094.Range32.Chunks.C0162
