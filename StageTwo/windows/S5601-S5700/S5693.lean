import Joins.G57
import Direct300.Search

namespace Direct300.S5693
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19945295945 19948639922 66276178302 66287822251

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5693
