import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0122
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1329594368,1331691520]. -/
theorem ok :
    finalOK (runWide bank 634 ⟨1461892472016560902372,1461893489043784590470,23098692411729,23098698288291,p0122,true⟩)
      1464190190799719818263 1464191208596313772043 23100425288687 23100431169345 = true := by decide +kernel

end Psi094.Range32.Chunks.C0122
