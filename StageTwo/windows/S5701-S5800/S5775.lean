import Joins.G58
import Direct300.Search

namespace Direct300.S5775
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20219417421 20222759313 67230982154 67242626102

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5775
