import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0363
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1835008000,1837105152]. -/
theorem ok :
    finalOK (runWide bank 875 ⟨2017618911923266756227,2017620115790745429287,23452927019480,23452933883179,p0363,true⟩)
      2019925592474973363648 2019926797148155530824 23454182884836 23454189752631 = true := by decide +kernel

end Psi094.Range32.Chunks.C0363
