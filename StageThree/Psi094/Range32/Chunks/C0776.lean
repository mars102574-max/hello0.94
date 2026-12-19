import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0776
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2701131776,2703228928]. -/
theorem ok :
    finalOK (runWide bank 1288 ⟨2969941640413082642115,2969943206170261092177,23878021566177,23878030121524,p0776,true⟩)
      2972248764071658434187 2972250330833599715474 23878874890815 23878883450258 = true := by decide +kernel

end Psi094.Range32.Chunks.C0776
