import Joins.G66
import Direct300.Search

namespace Direct300.S6543
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22778894555 22782218353 76173535295 76185179245

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6543
