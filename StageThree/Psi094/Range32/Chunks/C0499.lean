import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0499
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2120220672,2122317824]. -/
theorem ok :
    finalOK (runWide bank 1011 ⟨2331219334741867931280,2331220650422919718114,23611774663954,23611782084709,p0499,true⟩)
      2333526128414442685878 2333527444946639229785 23612861673011 23612869097862 = true := by decide +kernel

end Psi094.Range32.Chunks.C0499
