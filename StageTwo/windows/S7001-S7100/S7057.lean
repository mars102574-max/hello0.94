import Joins.G71
import Direct300.Search

namespace Direct300.S7057
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24484500940 24487813871 82158525291 82170169242

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7057
