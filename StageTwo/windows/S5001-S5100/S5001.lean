import Joins.G51
import Direct300.Search

namespace Direct300.S5001
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17624830896 17628193883 58218565312 58230209261

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5001
