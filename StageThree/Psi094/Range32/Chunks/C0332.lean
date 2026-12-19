import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0332
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1769996288,1772093440]. -/
theorem ok :
    finalOK (runWide bank 844 ⟨1946133432367727768178,1946134611511934371353,23413266161637,23413272898360,p0332,true⟩)
      1948438239851524057070 1948439419789607233395 23414568127575 23414574868394 = true := by decide +kernel

end Psi094.Range32.Chunks.C0332
