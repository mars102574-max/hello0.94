import Joins.G76
import Direct300.Search

namespace Direct300.S7583
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26224372532 26227675197 88283242677 88294886628

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7583
