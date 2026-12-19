import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0168
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1426063360,1428160512]. -/
theorem ok :
    finalOK (runWide bank 680 ⟨1567968811365123585700,1567969863306730307686,23175706324752,23175712389730,p0168,true⟩)
      1570269984351547460311 1570271037052502311303 23177322063440 23177328132514 = true := by decide +kernel

end Psi094.Range32.Chunks.C0168
