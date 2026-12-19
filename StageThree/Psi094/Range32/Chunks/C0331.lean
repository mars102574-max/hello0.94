import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0331
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1767899136,1769996288]. -/
theorem ok :
    finalOK (runWide bank 843 ⟨1943828273269596616048,1943829451621831606777,23411962652171,23411969384798,p0331,true⟩)
      1946133432367727768178 1946134611511934371353 23413266161637 23413272898360 = true := by decide +kernel

end Psi094.Range32.Chunks.C0331
