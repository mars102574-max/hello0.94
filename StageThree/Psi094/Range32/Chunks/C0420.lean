import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0420
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1954545664,1956642816]. -/
theorem ok :
    finalOK (runWide bank 932 ⟨2149036919638060151840,2149038169618005930098,23522315911591,23522323008762,p0420,true⟩)
      2151341964442969671132 2151343215235510673072 23523495010705 23523502111972 = true := by decide +kernel

end Psi094.Range32.Chunks.C0420
