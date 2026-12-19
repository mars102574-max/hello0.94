import Joins.G67
import Direct300.Search

namespace Direct300.S6653
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23144380993 23147702389 77454369731 77466013681

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6653
