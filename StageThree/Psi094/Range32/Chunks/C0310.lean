import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0310
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1723858944,1725956096]. -/
theorem ok :
    finalOK (runWide bank 822 ⟨1895413172715681152005,1895414334469881236632,23384225790362,23384232436973,p0310,true⟩)
      1897715988383657781948 1897717150925348026811 23385562581010 23385569231717 = true := by decide +kernel

end Psi094.Range32.Chunks.C0310
