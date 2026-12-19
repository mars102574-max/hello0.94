import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0309
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1721761792,1723858944]. -/
theorem ok :
    finalOK (runWide bank 821 ⟨1893106841005185245335,1893108001970942704134,23382887372455,23382894014970,p0309,true⟩)
      1895413172715681152005 1895414334469881236632 23384225790362 23384232436973 = true := by decide +kernel

end Psi094.Range32.Chunks.C0309
