import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0273
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1646264320,1648361472]. -/
theorem ok :
    finalOK (runWide bank 785 ⟨1810094217657382559653,1810095350428029568959,23333586002134,23333592497193,p0273,true⟩)
      1812399232841203990967 1812400366392379448063 23334985760817 23334992259972 = true := by decide +kernel

end Psi094.Range32.Chunks.C0273
