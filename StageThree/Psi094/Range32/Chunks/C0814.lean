import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0814
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2780823552,2782920704]. -/
theorem ok :
    finalOK (runWide bank 1326 ⟨3057543997316105317807,3057545600239348705744,23909991171255,23909999882250,p0814,true⟩)
      3059849809160868876244 3059851413040401210531 23910820050780 23910828765871 = true := by decide +kernel

end Psi094.Range32.Chunks.C0814
