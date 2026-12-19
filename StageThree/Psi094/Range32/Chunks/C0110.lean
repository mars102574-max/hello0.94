import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0110
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1304428544,1306525696]. -/
theorem ok :
    finalOK (runWide bank 622 ⟨1434222201251627156064,1434223209215402760871,23077682022787,23077687850197,p0110,true⟩)
      1436533319478925469672 1436534328199260031424 23079448304708 23079454136214 = true := by decide +kernel

end Psi094.Range32.Chunks.C0110
