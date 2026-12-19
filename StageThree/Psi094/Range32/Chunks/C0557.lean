import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0557
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2241855488,2243952640]. -/
theorem ok :
    finalOK (runWide bank 1069 ⟨2464934906160729621760,2464936271389404538026,23673109362719,23673117021042,p0557,true⟩)
      2467235994232951514325 2467237360336181181182 23674137422072 23674145084491 = true := by decide +kernel

end Psi094.Range32.Chunks.C0557
