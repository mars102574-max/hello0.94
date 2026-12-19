import Joins.G71
import Direct300.Search

namespace Direct300.S7056
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24481187989 24484500940 82146881342 82158525291

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7056
