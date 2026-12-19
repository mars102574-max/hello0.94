import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0821
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2795503616,2797600768]. -/
theorem ok :
    finalOK (runWide bank 1333 ⟨3073684431062011149281,3073686040803958476526,23915780248481,23915788988148,p0821,true⟩)
      3075991885222708536053 3075993496008337487639 23916604776914 23916613520677 = true := by decide +kernel

end Psi094.Range32.Chunks.C0821
