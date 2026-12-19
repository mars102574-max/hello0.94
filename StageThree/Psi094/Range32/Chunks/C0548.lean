import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0548
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2222981120,2225078272]. -/
theorem ok :
    finalOK (runWide bank 1060 ⟨2444180562573420665548,2444181920048697124032,23663813314226,23663820935685,p0548,true⟩)
      2446481137932780787759 2446482496268043406025 23664850098291 23664857723846 = true := by decide +kernel

end Psi094.Range32.Chunks.C0548
