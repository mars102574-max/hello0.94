import Joins.G62
import Direct300.Search

namespace Direct300.S6165
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21520886850 21524219247 71772122421 71783766368

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6165
