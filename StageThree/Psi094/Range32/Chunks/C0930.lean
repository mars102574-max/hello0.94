import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0930
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3024093184,3026190336]. -/
theorem ok :
    finalOK (runWide bank 1442 ⟨3325014375533680951531,3325016096981064636219,24002200511773,24002209697904,p0930,true⟩)
      3327314878959729846867 3327316601475671984637 24002962735934 24002971926161 = true := by decide +kernel

end Psi094.Range32.Chunks.C0930
