import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0912
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2986344448,2988441600]. -/
theorem ok :
    finalOK (runWide bank 1424 ⟨3283522120395902846096,3283523823145554429743,23988389339244,23988398451647,p0912,true⟩)
      3285834950156978565083 3285836653858054695125 23989161194916 23989170311415 = true := by decide +kernel

end Psi094.Range32.Chunks.C0912
