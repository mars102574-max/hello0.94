import Joins.G20
import Direct300.Search

namespace Direct300.S1949
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7176319106 7179827271 22678664350 22690309361

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1949
