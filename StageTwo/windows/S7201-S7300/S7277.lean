import Joins.G73
import Direct300.Search

namespace Direct300.S7277
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25212862120 25216170659 84720194159 84731838108

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7277
