import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0803
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2757754880,2759852032]. -/
theorem ok :
    finalOK (runWide bank 1315 ⟨3032181220889373716297,3032182812879216619961,23900832015554,23900840681493,p0803,true⟩)
      3034481477107317454368 3034483070082534909577 23901667826061 23901676496096 = true := by decide +kernel

end Psi094.Range32.Chunks.C0803
