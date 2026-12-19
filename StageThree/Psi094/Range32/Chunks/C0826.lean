import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0826
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2805989376,2808086528]. -/
theorem ok :
    finalOK (runWide bank 1338 ⟨3085221436345141872833,3085223051133701304150,23919896721315,23919905481462,p0826,true⟩)
      3087525009702030184823 3087526625491183453496 23920718169691 23920726933934 = true := by decide +kernel

end Psi094.Range32.Chunks.C0826
