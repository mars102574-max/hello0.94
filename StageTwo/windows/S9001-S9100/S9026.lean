import Joins.G91
import Direct300.Search

namespace Direct300.S9026
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30971807487 30975085532 105085461669 105097105621

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9026
