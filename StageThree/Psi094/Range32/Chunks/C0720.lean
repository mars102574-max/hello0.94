import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0720
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2583691264,2585788416]. -/
theorem ok :
    finalOK (runWide bank 1232 ⟨2840823051527855923833,2840824563677582829253,23829146460739,23829154786710,p0720,true⟩)
      2843130601962846455930 2843132115079668483986 23830038557265 23830046887332 = true := by decide +kernel

end Psi094.Range32.Chunks.C0720
