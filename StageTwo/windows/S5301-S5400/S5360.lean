import Joins.G54
import Direct300.Search

namespace Direct300.S5360
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18830295442 18833648235 62398743148 62410387100

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5360
