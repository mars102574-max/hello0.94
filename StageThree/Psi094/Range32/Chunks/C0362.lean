import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0362
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1832910848,1835008000]. -/
theorem ok :
    finalOK (runWide bank 874 ⟨2015306280924015243140,2015307483988919917584,23451669718021,23451676577624,p0362,true⟩)
      2017618911923266756227 2017620115790745429287 23452927019480 23452933883179 = true := by decide +kernel

end Psi094.Range32.Chunks.C0362
