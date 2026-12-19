import Joins.G42
import Direct300.Search

namespace Direct300.S4108
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14608987790 14612380347 47820239706 47831884717

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4108
