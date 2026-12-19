import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0561
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2250244096,2252341248]. -/
theorem ok :
    finalOK (runWide bank 1073 ⟨2474159507787718300786,2474160876503081961992,23677215845136,23677223519843,p0561,true⟩)
      2476469897513406477544 2476471267086486366496 23678240073785 23678247752588 = true := by decide +kernel

end Psi094.Range32.Chunks.C0561
