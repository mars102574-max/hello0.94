import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0108
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1300234240,1302331392]. -/
theorem ok :
    finalOK (runWide bank 620 ⟨1429609984441424977761,1429610990895521898584,23074140923863,23074146743081,p0108,true⟩)
      1431919171508156395005 1431920178718074210233 23075912898896 23075918722210 = true := by decide +kernel

end Psi094.Range32.Chunks.C0108
