import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0292
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1686110208,1688207360]. -/
theorem ok :
    finalOK (runWide bank 804 ⟨1853893222129549395511,1853894369740042550081,23359881396476,23359887969359,p0292,true⟩)
      1856204913527410106947 1856206061922880851860 23361248096758 23361254673737 = true := by decide +kernel

end Psi094.Range32.Chunks.C0292
