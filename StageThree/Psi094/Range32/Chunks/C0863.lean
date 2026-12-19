import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0863
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2883584000,2885681152]. -/
theorem ok :
    finalOK (runWide bank 1375 ⟨3170548374155410578974,3170550026176594371630,23949888862062,23949897773761,p0863,true⟩)
      3172852571565125648441 3172854224564894734448 23950688213966 23950697129761 = true := by decide +kernel

end Psi094.Range32.Chunks.C0863
