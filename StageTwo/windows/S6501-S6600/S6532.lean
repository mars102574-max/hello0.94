import Joins.G66
import Direct300.Search

namespace Direct300.S6532
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22742331328 22745655368 76045451854 76057095803

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6532
