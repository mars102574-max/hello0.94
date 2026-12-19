import Joins.G44
import Direct300.Search

namespace Direct300.S4330
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15361256409 15364641086 50405431801 50417076809

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4330
