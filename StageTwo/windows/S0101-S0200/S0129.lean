import Joins.G02
import Direct300.Search

namespace Direct300.S0129
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 542577322 546581655 1491673527 1503322042

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0129
