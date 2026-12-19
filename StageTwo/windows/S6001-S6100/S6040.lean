import Joins.G61
import Direct300.Search

namespace Direct300.S6040
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21104150689 21107486057 70316628746 70328272694

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6040
