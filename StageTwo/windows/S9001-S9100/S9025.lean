import Joins.G91
import Direct300.Search

namespace Direct300.S9025
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30968529428 30971807487 105073817722 105085461669

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9025
