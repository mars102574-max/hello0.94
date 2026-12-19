import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0252
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1602224128,1604321280]. -/
theorem ok :
    finalOK (runWide bank 764 ⟨1761668073363844377722,1761669189820289704962,23303771758264,23303778167307,p0252,true⟩)
      1763979214619279583679 1763980331852792780417 23305209966937 23305216380076 = true := by decide +kernel

end Psi094.Range32.Chunks.C0252
