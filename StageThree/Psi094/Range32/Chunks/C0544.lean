import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0544
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2214592512,2216689664]. -/
theorem ok :
    finalOK (runWide bank 1056 ⟨2434956283184518535963,2434957637205174221197,23659656373818,23659663978893,p0544,true⟩)
      2437261375987273705357 2437262730848068686978 23660697083253 23660704692424 = true := by decide +kernel

end Psi094.Range32.Chunks.C0544
