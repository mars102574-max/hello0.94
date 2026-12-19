import Joins.G51
import Direct300.Search

namespace Direct300.S5081
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17893777210 17897137858 59150081265 59161725214

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5081
