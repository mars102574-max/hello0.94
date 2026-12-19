import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0599
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2329935872,2332033024]. -/
theorem ok :
    finalOK (runWide bank 1111 ⟨2561799371779224129262,2561800773742455797069,23715481020289,23715488850644,p0599,true⟩)
      2564102691089610735878 2564104093934926413771 23716470232469 23716478066920 = true := by decide +kernel

end Psi094.Range32.Chunks.C0599
