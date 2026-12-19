import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0102
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1287651328,1289748480]. -/
theorem ok :
    finalOK (runWide bank 614 ⟨1415784533075594314333,1415785535006182507543,23063448681227,23063454475869,p0102,true⟩)
      1418088949287813935245 1418089951972203047685 23065237957949 23065243756687 = true := by decide +kernel

end Psi094.Range32.Chunks.C0102
