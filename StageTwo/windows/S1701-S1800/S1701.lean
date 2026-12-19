import Joins.G18
import Direct300.Search

namespace Direct300.S1701
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6303629998 6307160102 19790702014 19802347021

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1701
