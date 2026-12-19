import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0792
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2734686208,2736783360]. -/
theorem ok :
    finalOK (runWide bank 1304 ⟨3006822716711723990182,3006824298016181417930,23891595920351,23891604541234,p0792,true⟩)
      3009123255134176180920 3009124837417672870155 23892438778728 23892447403707 = true := by decide +kernel

end Psi094.Range32.Chunks.C0792
