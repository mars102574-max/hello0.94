import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0915
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2992635904,2994733056]. -/
theorem ok :
    finalOK (runWide bank 1427 ⟨3290447794389624041886,3290449500153878427179,23990703282617,23990712407308,p0915,true⟩)
      3292749511311053820053 3292751218189006155706 23991473516167 23991482644954 = true := by decide +kernel

end Psi094.Range32.Chunks.C0915
