import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0034
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1145044992,1147142144]. -/
theorem ok :
    finalOK (runWide bank 546 ⟨1258976272858649575577,1258977223577907957194,22934392591582,22934398107696,p0034,true⟩)
      1261284800864132933343 1261285752336563540132 22936404505506 22936410025716 = true := by decide +kernel

end Psi094.Range32.Chunks.C0034
