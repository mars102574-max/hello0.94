import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0562
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2252341248,2254438400]. -/
theorem ok :
    finalOK (runWide bank 1074 ⟨2476469897513406477544,2476471267086486366496,23678240073785,23678247752588,p0562,true⟩)
      2478774941109876640532 2478776311539039769513 23679263349219 23679271032118 = true := by decide +kernel

end Psi094.Range32.Chunks.C0562
