import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0423
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1960837120,1962934272]. -/
theorem ok :
    finalOK (runWide bank 935 ⟨2155948424381225447097,2155949676823524726121,23525849422324,23525856531783,p0423,true⟩)
      2158254473843775743008 2158255727099847542925 23527024740241 23527031853796 = true := by decide +kernel

end Psi094.Range32.Chunks.C0423
