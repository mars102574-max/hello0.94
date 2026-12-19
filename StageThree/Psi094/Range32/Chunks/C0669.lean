import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0669
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2476736512,2478833664]. -/
theorem ok :
    finalOK (runWide bank 1181 ⟨2723195856185402081927,2723197321182711629438,23782662158887,23782670275962,p0669,true⟩)
      2725502676844356469291 2725504142757296520944 23783592763314 23783600884485 = true := by decide +kernel

end Psi094.Range32.Chunks.C0669
