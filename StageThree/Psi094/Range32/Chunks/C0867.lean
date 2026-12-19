import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0867
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2891972608,2894069760]. -/
theorem ok :
    finalOK (runWide bank 1379 ⟨3179761935850009793248,3179763591879436067594,23953082788760,23953091716843,p0867,true⟩)
      3182070692083906146078 3182072349142147062636 23953879822855 23953888755034 = true := by decide +kernel

end Psi094.Range32.Chunks.C0867
