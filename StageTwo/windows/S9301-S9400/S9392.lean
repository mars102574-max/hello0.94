import Joins.G94
import Direct300.Search

namespace Direct300.S9392
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32170548248 32173820724 109347147154 109358791101

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9392
