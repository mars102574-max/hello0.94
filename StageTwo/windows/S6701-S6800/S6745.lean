import Joins.G68
import Direct300.Search

namespace Direct300.S6745
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23449859282 23453178702 78525613076 78537257025

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6745
