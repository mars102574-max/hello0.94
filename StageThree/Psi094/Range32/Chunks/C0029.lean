import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0029
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1134559232,1136656384]. -/
theorem ok :
    finalOK (runWide bank 541 ⟨1247465285941656732068,1247466232905111702351,22924277426709,22924282922343,p0029,true⟩)
      1249768039850877689837 1249768987565720456902 22926307917922 22926313417652 = true := by decide +kernel

end Psi094.Range32.Chunks.C0029
