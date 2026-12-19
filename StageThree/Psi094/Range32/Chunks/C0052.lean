import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0052
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1182793728,1184890880]. -/
theorem ok :
    finalOK (runWide bank 564 ⟨1300494020918399618993,1300494985199172455807,22970055521304,22970061111146,p0052,true⟩)
      1302798152925998332983 1302799117958460516283 22972003281869 22972008875807 = true := by decide +kernel

end Psi094.Range32.Chunks.C0052
