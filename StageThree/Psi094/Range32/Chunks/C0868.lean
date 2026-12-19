import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0868
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2894069760,2896166912]. -/
theorem ok :
    finalOK (runWide bank 1380 ⟨3182070692083906146078,3182072349142147062636,23953879822855,23953888755034,p0868,true⟩)
      3184377045937819839517 3184378703977910594483 23954676279600 23954685215875 = true := by decide +kernel

end Psi094.Range32.Chunks.C0868
