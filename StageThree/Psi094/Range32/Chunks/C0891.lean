import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0891
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2942304256,2944401408]. -/
theorem ok :
    finalOK (runWide bank 1403 ⟨3235110476473713706083,3235112156920813030694,23972053930069,23972062956456,p0891,true⟩)
      3237416142268087665733 3237417823714893159106 23972837334746 23972846365229 = true := by decide +kernel

end Psi094.Range32.Chunks.C0891
