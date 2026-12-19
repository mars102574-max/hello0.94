import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0518
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2160066560,2162163712]. -/
theorem ok :
    finalOK (runWide bank 1030 ⟨2375014999605837384451,2375016331385774781723,23632246281024,23632253779603,p0518,true⟩)
      2377321948760169723631 2377323281399338510355 23633313248125 23633320750800 = true := by decide +kernel

end Psi094.Range32.Chunks.C0518
