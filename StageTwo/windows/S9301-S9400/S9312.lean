import Joins.G94
import Direct300.Search

namespace Direct300.S9312
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31908701736 31911975409 108415631202 108427275151

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9312
