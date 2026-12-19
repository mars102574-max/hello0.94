import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0253
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1604321280,1606418432]. -/
theorem ok :
    finalOK (runWide bank 765 ⟨1763979214619279583679,1763980331852792780417,23305209966937,23305216380076,p0253,true⟩)
      1766283304611596296975 1766284422618790149174 23306646296819 23306652714054 = true := by decide +kernel

end Psi094.Range32.Chunks.C0253
