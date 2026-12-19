import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0842
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2839543808,2841640960]. -/
theorem ok :
    finalOK (runWide bank 1354 ⟨3122112243146901525758,3122113873994085981741,23932966813764,23932975639447,p0842,true⟩)
      3124415674575679275502 3124417306391127021734 23933778558773 23933787388552 = true := by decide +kernel

end Psi094.Range32.Chunks.C0842
