import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0469
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2057306112,2059403264]. -/
theorem ok :
    finalOK (runWide bank 981 ⟨2262034909351490123617,2262036199909856713905,23578654400228,23578661698103,p0469,true⟩)
      2264333859157094792666 2264335150545872639894 23579774634316 23579781936287 = true := by decide +kernel

end Psi094.Range32.Chunks.C0469
