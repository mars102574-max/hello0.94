import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0559
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2246049792,2248146944]. -/
theorem ok :
    finalOK (runWide bank 1071 ⟨2469545610338234862986,2469546977319679052021,23675164521062,23675172187577,p0559,true⟩)
      2471855421234143005697 2471856789072445594521 23676190661488 23676198332099 = true := by decide +kernel

end Psi094.Range32.Chunks.C0559
