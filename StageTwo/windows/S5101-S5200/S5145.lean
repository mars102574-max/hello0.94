import Joins.G52
import Direct300.Search

namespace Direct300.S5145
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18108800504 18112159309 59895294027 59906937975

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5145
