import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0317
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1738539008,1740636160]. -/
theorem ok :
    finalOK (runWide bank 829 ⟨1911543681852666676459,1911544849127098681797,23393549372762,23393556048045,p0317,true⟩)
      1913849216533108732110 1913850384594697781095 23394874882452 23394881561831 = true := by decide +kernel

end Psi094.Range32.Chunks.C0317
