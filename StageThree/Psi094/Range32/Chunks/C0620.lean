import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0620
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2373976064,2376073216]. -/
theorem ok :
    finalOK (runWide bank 1132 ⟨2610213443909679200189,2610214864497085647946,23736069846518,23736077762889,p0620,true⟩)
      2612519378974411382654 2612520800454135895578 23737040715631 23737048636098 = true := by decide +kernel

end Psi094.Range32.Chunks.C0620
