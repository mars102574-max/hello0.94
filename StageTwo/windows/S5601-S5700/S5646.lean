import Joins.G57
import Direct300.Search

namespace Direct300.S5646
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19788100025 19791445212 65728912681 65740556630

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5646
