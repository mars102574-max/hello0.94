import Joins.G93
import Direct300.Search

namespace Direct300.S9204
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31555056205 31558331511 107158084665 107169728613

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9204
