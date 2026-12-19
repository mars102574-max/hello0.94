import Joins.G67
import Direct300.Search

namespace Direct300.S6652
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23141059575 23144380993 77442725780 77454369731

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6652
