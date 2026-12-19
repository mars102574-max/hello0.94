import Joins.G73
import Direct300.Search

namespace Direct300.S7265
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25173158119 25176466894 84580466767 84592110717

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7265
