import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0018
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1111490560,1113587712]. -/
theorem ok :
    finalOK (runWide bank 530 ⟨1222119001261943699716,1222119939953083699477,22901690978262,22901696428840,p0018,true⟩)
      1224421446733155741611 1224422386175915574049 22903763572162 22903769026836 = true := by decide +kernel

end Psi094.Range32.Chunks.C0018
