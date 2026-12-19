import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0529
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2183135232,2185232384]. -/
theorem ok :
    finalOK (runWide bank 1041 ⟨2400376803716460895036,2400378144898112032177,23643926356531,23643933900166,p0529,true⟩)
      2402681487774964948905 2402682829801650741718 23644982054622 23644989602353 = true := by decide +kernel

end Psi094.Range32.Chunks.C0529
