import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0901
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2963275776,2965372928]. -/
theorem ok :
    finalOK (runWide bank 1413 ⟨3258158870403054778339,3258160561445553670735,23979862971442,23979872038789,p0901,true⟩)
      3260465926400924638583 3260467618546894477367 23980640833794 23980649905237 = true := by decide +kernel

end Psi094.Range32.Chunks.C0901
