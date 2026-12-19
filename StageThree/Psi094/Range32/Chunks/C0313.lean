import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0313
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1730150400,1732247552]. -/
theorem ok :
    finalOK (runWide bank 825 ⟨1902326679791940736400,1902327843906804966595,23388231296329,23388237955228,p0313,true⟩)
      1904628673467539580985 1904629838373268637366 23389563228852 23389569891847 = true := by decide +kernel

end Psi094.Range32.Chunks.C0313
