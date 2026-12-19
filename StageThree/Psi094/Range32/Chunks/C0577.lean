import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0577
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2283798528,2285895680]. -/
theorem ok :
    finalOK (runWide bank 1089 ⟨2511069793381614250055,2511071176049712904639,23693490101249,23693497841492,p0577,true⟩)
      2513377138270851389673 2513378521837563383541 23694499288408 23694507032747 = true := by decide +kernel

end Psi094.Range32.Chunks.C0577
