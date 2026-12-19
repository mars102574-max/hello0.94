import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0815
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2782920704,2785017856]. -/
theorem ok :
    finalOK (runWide bank 1327 ⟨3059849809160868876244,3059851413040401210531,23910820050780,23910828765871,p0815,true⟩)
      3062153154322168741390 3062154759195537533240 23911648305909 23911657025096 = true := by decide +kernel

end Psi094.Range32.Chunks.C0815
