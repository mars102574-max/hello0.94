import Joins.G47
import Direct300.Search

namespace Direct300.S4650
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16442552234 16445925989 54131539070 54143183022

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4650
