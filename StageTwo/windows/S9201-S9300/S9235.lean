import Joins.G93
import Direct300.Search

namespace Direct300.S9235
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31656583637 31659858472 107519047098 107530691044

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9235
