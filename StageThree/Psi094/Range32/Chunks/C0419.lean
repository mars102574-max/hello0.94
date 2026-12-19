import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0419
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1952448512,1954545664]. -/
theorem ok :
    finalOK (runWide bank 931 ⟨2146729509007256476155,2146730758161843138597,23521135546671,23521142639746,p0419,true⟩)
      2149036919638060151840 2149038169618005930098 23522315911591 23522323008762 = true := by decide +kernel

end Psi094.Range32.Chunks.C0419
