import Joins.G71
import Direct300.Search

namespace Direct300.S7031
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24398357611 24401671070 81855782607 81867426556

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7031
