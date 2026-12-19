import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0558
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2243952640,2246049792]. -/
theorem ok :
    finalOK (runWide bank 1070 ⟨2467235994232951514325,2467237360336181181182,23674137422072,23674145084491,p0558,true⟩)
      2469545610338234862986 2469546977319679052021 23675164521062 23675172187577 = true := by decide +kernel

end Psi094.Range32.Chunks.C0558
