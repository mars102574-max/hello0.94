import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0708
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2558525440,2560622592]. -/
theorem ok :
    finalOK (runWide bank 1220 ⟨2813140966952729194890,2813142467995664071433,23818384460359,23818392737178,p0708,true⟩)
      2815444105243519767489 2815445607268285213738 23819285328043 23819293608958 = true := by decide +kernel

end Psi094.Range32.Chunks.C0708
