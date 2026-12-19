import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0768
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2684354560,2686451712]. -/
theorem ok :
    finalOK (runWide bank 1280 ⟨2951485095073349500093,2951486653073430892672,23871171022138,23871179544717,p0768,true⟩)
      2953786854398536395837 2953788413395746352834 23872029677996 23872038204671 = true := by decide +kernel

end Psi094.Range32.Chunks.C0768
