import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0103
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1289748480,1291845632]. -/
theorem ok :
    finalOK (runWide bank 615 ⟨1418088949287813935245,1418089951972203047685,23065237957949,23065243756687,p0103,true⟩)
      1420399529712084005305 1420400533152339871602 23067024327621 23067030130455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0103
