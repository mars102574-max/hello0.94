import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0785
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2720006144,2722103296]. -/
theorem ok :
    finalOK (runWide bank 1297 ⟨2990697765443194935649,2990699339902466768553,23885677750760,23885686342971,p0785,true⟩)
      2993000827542094559209 2993002402943534767963 23886525156368 23886533752675 = true := by decide +kernel

end Psi094.Range32.Chunks.C0785
