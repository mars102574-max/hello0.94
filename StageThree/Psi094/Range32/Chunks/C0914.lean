import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0914
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2990538752,2992635904]. -/
theorem ok :
    finalOK (runWide bank 1426 ⟨3288135583619239249142,3288137288431697313331,23989932509118,23989941629713,p0914,true⟩)
      3290447794389624041886 3290449500153878427179 23990703282617 23990712407308 = true := by decide +kernel

end Psi094.Range32.Chunks.C0914
