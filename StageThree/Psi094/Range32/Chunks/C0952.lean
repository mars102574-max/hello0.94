import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0952
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3070230528,3072327680]. -/
theorem ok :
    finalOK (runWide bank 1464 ⟨3375751732088983239724,3375753476802517381937,24018848580675,24018857856918,p0952,true⟩)
      3378060039527576207523 3378061785265905141254 24019599354514 24019608634853 = true := by decide +kernel

end Psi094.Range32.Chunks.C0952
