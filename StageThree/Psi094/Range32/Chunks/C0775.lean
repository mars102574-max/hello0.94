import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0775
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2699034624,2701131776]. -/
theorem ok :
    finalOK (runWide bank 1287 ⟨2967635888577145491059,2967637453395421570508,23877167578755,23877176130006,p0775,true⟩)
      2969941640413082642115 2969943206170261092177 23878021566177 23878030121524 = true := by decide +kernel

end Psi094.Range32.Chunks.C0775
