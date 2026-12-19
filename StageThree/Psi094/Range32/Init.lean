import Psi094.Range32.Data

namespace Psi094.Range32.Init
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

theorem book_ok : checkBook ps book = true := by decide +kernel
#print axioms book_ok
end Psi094.Range32.Init
