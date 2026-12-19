import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0929
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3021996032,3024093184]. -/
theorem ok :
    finalOK (runWide bank 1441 ⟨3322706780718171196264,3322708501036921502310,24001437758840,24001446940875,p0929,true⟩)
      3325014375533680951531 3325016096981064636219 24002200511773 24002209697904 = true := by decide +kernel

end Psi094.Range32.Chunks.C0929
