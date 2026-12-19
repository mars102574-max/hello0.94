import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0283
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1667235840,1669332992]. -/
theorem ok :
    finalOK (runWide bank 795 ⟨1833143693959585533642,1833144834528634070275,23347504039651,23347510575670,p0283,true⟩)
      1835447717188785574610 1835448858540261931000 23348886202332 23348892742447 = true := by decide +kernel

end Psi094.Range32.Chunks.C0283
