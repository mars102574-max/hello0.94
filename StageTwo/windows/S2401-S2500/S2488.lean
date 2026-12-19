import Joins.G25
import Direct300.Search

namespace Direct300.S2488
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9056348464 9059817931 28955324433 28966969442

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2488
