import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0251
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1600126976,1602224128]. -/
theorem ok :
    finalOK (runWide bank 763 ⟨1759364287204118654953,1759365402886817449914,23302331665882,23302338070829,p0251,true⟩)
      1761668073363844377722 1761669189820289704962 23303771758264 23303778167307 = true := by decide +kernel

end Psi094.Range32.Chunks.C0251
