import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0421
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1956642816,1958739968]. -/
theorem ok :
    finalOK (runWide bank 933 ⟨2151341964442969671132,2151343215235510673072,23523495010705,23523502111972,p0421,true⟩)
      2153646713003392708631 2153647964612855030244 23524672846718 23524679952081 = true := by decide +kernel

end Psi094.Range32.Chunks.C0421
