import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0794
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2738880512,2740977664]. -/
theorem ok :
    finalOK (runWide bank 1306 ⟨3011431038553253072985,3011432621789251436994,23893280991484,23893289620559,p0794,true⟩)
      3013741917859908530139 3013743502010150670699 23894122559602 23894131192773 = true := by decide +kernel

end Psi094.Range32.Chunks.C0794
