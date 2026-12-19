import Joins.G25
import Direct300.Search

namespace Direct300.S2448
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8917517801 8920989811 28489524055 28501169064

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2448
