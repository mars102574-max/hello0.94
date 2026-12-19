import Joins.G02
import Direct300.Search

namespace Direct300.S0127
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 534563790 538571372 1468376501 1480025015

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0127
