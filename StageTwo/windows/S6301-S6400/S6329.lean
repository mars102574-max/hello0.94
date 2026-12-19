import Joins.G64
import Direct300.Search

namespace Direct300.S6329
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22067088918 22070417516 73681730122 73693374072

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6329
