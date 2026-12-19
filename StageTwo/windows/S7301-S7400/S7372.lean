import Joins.G74
import Direct300.Search

namespace Direct300.S7372
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25527086083 25530392770 85826369352 85838013302

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7372
