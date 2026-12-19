import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0135
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1356857344,1358954496]. -/
theorem ok :
    finalOK (runWide bank 647 ⟨1491886234445286652472,1491887261328214178885,23121009543573,23121015473383,p0135,true⟩)
      1494193125258321934882 1494194152898650968793 23122707629050 23122713562956 = true := by decide +kernel

end Psi094.Range32.Chunks.C0135
