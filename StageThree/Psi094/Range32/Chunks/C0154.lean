import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0154
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1396703232,1398800384]. -/
theorem ok :
    finalOK (runWide bank 666 ⟨1535690114372965907839,1535691155675346885516,23152833077636,23152839085270,p0154,true⟩)
      1537995084117317111746 1537996126178555771188 23154482755427 23154488767157 = true := by decide +kernel

end Psi094.Range32.Chunks.C0154
