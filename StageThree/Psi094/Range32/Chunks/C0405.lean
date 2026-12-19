import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0405
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1923088384,1925185536]. -/
theorem ok :
    finalOK (runWide bank 917 ⟨2114438338142222071443,2114439575871977326313,23504475987904,23504483023635,p0405,true⟩)
      2116746407083462402782 2116747645622818674274 23505674363897 23505681403724 = true := by decide +kernel

end Psi094.Range32.Chunks.C0405
