import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0772
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2692743168,2694840320]. -/
theorem ok :
    finalOK (runWide bank 1284 ⟨2960713827795291412317,2960715389669572572468,23874601629506,23874610168469,p0772,true⟩)
      2963019570732300503630 2963021133607973569379 23875457611455 23875466154514 = true := by decide +kernel

end Psi094.Range32.Chunks.C0772
