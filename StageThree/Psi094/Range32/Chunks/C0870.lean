import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0870
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2898264064,2900361216]. -/
theorem ok :
    finalOK (runWide bank 1382 ⟨3186683009260434729588,3186684668329501123414,23955472159822,23955481100193,p0870,true⟩)
      3188985922966177918619 3188987583016637399209 23956267464364 23956276408831 = true := by decide +kernel

end Psi094.Range32.Chunks.C0870
