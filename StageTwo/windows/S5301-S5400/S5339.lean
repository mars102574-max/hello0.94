import Joins.G54
import Direct300.Search

namespace Direct300.S5339
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18759880480 18763233847 62154220213 62165864160

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5339
