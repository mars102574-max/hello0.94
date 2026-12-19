import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0109
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1302331392,1304428544]. -/
theorem ok :
    finalOK (runWide bank 621 ⟨1431919171508156395005,1431920178718074210233,23075912898896,23075918722210,p0109,true⟩)
      1434222201251627156064 1434223209215402760871 23077682022787 23077687850197 = true := by decide +kernel

end Psi094.Range32.Chunks.C0109
