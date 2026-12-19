import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0123
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1331691520,1333788672]. -/
theorem ok :
    finalOK (runWide bank 635 ⟨1464190190799719818263,1464191208596313772043,23100425288687,23100431169345,p0123,true⟩)
      1466504662615492474659 1466505681170825063422 23102155438840 23102161323594 = true := by decide +kernel

end Psi094.Range32.Chunks.C0123
