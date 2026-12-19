import Joins.G82
import Direct300.Search

namespace Direct300.S8116
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27982096063 27985389084 94489467710 94501111659

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8116
