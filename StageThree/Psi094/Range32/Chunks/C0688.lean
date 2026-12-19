import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0688
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2516582400,2518679552]. -/
theorem ok :
    finalOK (runWide bank 1200 ⟨2767004307514531877868,2767005790068916771284,23800210344546,23800218539445,p0688,true⟩)
      2769312055999013267325 2769313539456805101252 23801126220478 23801134419473 = true := by decide +kernel

end Psi094.Range32.Chunks.C0688
