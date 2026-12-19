import Joins.G58
import Direct300.Search

namespace Direct300.S5753
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20145889396 20149231845 66974815265 66986459215

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5753
