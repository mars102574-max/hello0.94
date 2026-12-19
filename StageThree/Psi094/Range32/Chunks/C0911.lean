import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0911
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2984247296,2986344448]. -/
theorem ok :
    finalOK (runWide bank 1423 ⟨3281220291614094963796,3281221993253615861727,23987616941350,23987626049657,p0911,true⟩)
      3283522120395902846096 3283523823145554429743 23988389339244 23988398451647 = true := by decide +kernel

end Psi094.Range32.Chunks.C0911
