import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0404
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1920991232,1923088384]. -/
theorem ok :
    finalOK (runWide bank 916 ⟨2112135651745297370630,2112136888667584476505,23503276304345,23503283335980,p0404,true⟩)
      2114438338142222071443 2114439575871977326313 23504475987904 23504483023635 = true := by decide +kernel

end Psi094.Range32.Chunks.C0404
