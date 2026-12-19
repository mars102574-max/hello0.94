import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0543
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2212495360,2214592512]. -/
theorem ok :
    finalOK (runWide bank 1055 ⟨2432650393043256182415,2432651746184067390907,23658614678400,23658622279379,p0543,true⟩)
      2434956283184518535963 2434957637205174221197 23659656373818 23659663978893 = true := by decide +kernel

end Psi094.Range32.Chunks.C0543
