import Joins.G82
import Direct300.Search

namespace Direct300.S8113
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27972216895 27975509969 94454535862 94466179814

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8113
