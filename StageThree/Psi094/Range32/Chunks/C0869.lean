import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0869
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2896166912,2898264064]. -/
theorem ok :
    finalOK (runWide bank 1381 ⟨3184377045937819839517,3184378703977910594483,23954676279600,23954685215875,p0869,true⟩)
      3186683009260434729588 3186684668329501123414 23955472159822 23955481100193 = true := by decide +kernel

end Psi094.Range32.Chunks.C0869
