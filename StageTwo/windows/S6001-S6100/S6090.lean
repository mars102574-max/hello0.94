import Joins.G61
import Direct300.Search

namespace Direct300.S6090
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21270889746 21274223918 70898826214 70910470163

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6090
