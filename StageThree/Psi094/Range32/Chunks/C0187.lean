import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0187
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1465909248,1468006400]. -/
theorem ok :
    finalOK (runWide bank 699 ⟨1611778654606014907701,1611779721028805864092,23206006558074,23206012700876,p0187,true⟩)
      1614081557371415944892 1614082624556749638679 23207578409507 23207584556405 = true := by decide +kernel

end Psi094.Range32.Chunks.C0187
