import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0074
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1228931072,1231028224]. -/
theorem ok :
    finalOK (runWide bank 586 ⟨1351206288515349504135,1351207269345616722410,23012128882276,23012134562230,p0074,true⟩)
      1353520712509028441068 1353521694094866257742 23014003580835 23014009264885 = true := by decide +kernel

end Psi094.Range32.Chunks.C0074
