import Joins.G90
import Direct300.Search

namespace Direct300.S8917
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30614407070 30617686820 103816271184 103827915134

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8917
