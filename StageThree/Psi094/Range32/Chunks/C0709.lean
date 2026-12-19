import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0709
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2560622592,2562719744]. -/
theorem ok :
    finalOK (runWide bank 1221 ⟨2815444105243519767489,2815445607268285213738,23819285328043,23819293608958,p0709,true⟩)
      2817749331519158981560 2817750834430604157286 23820185458213 23820193743224 = true := by decide +kernel

end Psi094.Range32.Chunks.C0709
