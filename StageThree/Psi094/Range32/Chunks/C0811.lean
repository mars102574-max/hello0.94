import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0811
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2774532096,2776629248]. -/
theorem ok :
    finalOK (runWide bank 1323 ⟨3050626300694475368808,3050627900600464069871,23907500776888,23907509475595,p0811,true⟩)
      3052932231144489725060 3052933832005478129427 23908331535255 23908340238058 = true := by decide +kernel

end Psi094.Range32.Chunks.C0811
