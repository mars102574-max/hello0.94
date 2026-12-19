import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0864
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2885681152,2887778304]. -/
theorem ok :
    finalOK (runWide bank 1376 ⟨3172852571565125648441,3172854224564894734448,23950688213966,23950697129761,p0864,true⟩)
      3175155875725977818418 3175157529750333193372 23951486985157 23951495905048 = true := by decide +kernel

end Psi094.Range32.Chunks.C0864
