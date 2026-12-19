import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0560
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2248146944,2250244096]. -/
theorem ok :
    finalOK (runWide bank 1072 ⟨2471855421234143005697,2471856789072445594521,23676190661488,23676198332099,p0560,true⟩)
      2474159507787718300786 2474160876503081961992 23677215845136 23677223519843 = true := by decide +kernel

end Psi094.Range32.Chunks.C0560
