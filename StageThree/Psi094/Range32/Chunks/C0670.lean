import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0670
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2478833664,2480930816]. -/
theorem ok :
    finalOK (runWide bank 1182 ⟨2725502676844356469291,2725504142757296520944,23783592763314,23783600884485,p0670,true⟩)
      2727811645036035012454 2727813111885895385116 23784522580721 23784530705988 = true := by decide +kernel

end Psi094.Range32.Chunks.C0670
