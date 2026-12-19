import Joins.G56
import Direct300.Search

namespace Direct300.S5595
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19617461093 19620807605 65135071258 65146715208

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5595
