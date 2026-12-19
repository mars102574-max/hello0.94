import Joins.G61
import Direct300.Search

namespace Direct300.S6038
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21097479880 21100815297 70293340845 70304984797

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6038
