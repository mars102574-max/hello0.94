import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0607
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2346713088,2348810240]. -/
theorem ok :
    finalOK (runWide bank 1119 ⟨2580242054314890697079,2580243463341142566919,23723369909767,23723377772890,p0607,true⟩)
      2582544526127039173640 2582545936038589579020 23724352052969 23724359920188 = true := by decide +kernel

end Psi094.Range32.Chunks.C0607
