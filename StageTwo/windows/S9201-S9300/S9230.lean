import Joins.G93
import Direct300.Search

namespace Direct300.S9230
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31640209231 31643484143 107460827347 107472471300

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9230
