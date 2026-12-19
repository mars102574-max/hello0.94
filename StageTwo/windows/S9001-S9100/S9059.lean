import Joins.G91
import Direct300.Search

namespace Direct300.S9059
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31079974749 31083252281 105469712001 105481355950

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9059
