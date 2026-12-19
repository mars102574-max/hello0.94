import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0106
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1296039936,1298137088]. -/
theorem ok :
    finalOK (runWide bank 618 ⟨1425002506164857262668,1425003511111173889519,23070588383527,23070594194553,p0106,true⟩)
      1427305616361213138796 1427306622061210820081 23072366088491 23072371903613 = true := by decide +kernel

end Psi094.Range32.Chunks.C0106
