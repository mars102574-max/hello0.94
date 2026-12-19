import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0554
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2235564032,2237661184]. -/
theorem ok :
    finalOK (runWide bank 1066 ⟨2458011553537754802661,2458012916159638549082,23670019404531,23670027050566,p0554,true⟩)
      2460322294700240255265 2460323658209476012604 23671050355756 23671058005887 = true := by decide +kernel

end Psi094.Range32.Chunks.C0554
