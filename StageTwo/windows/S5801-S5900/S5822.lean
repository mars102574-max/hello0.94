import Joins.G59
import Direct300.Search

namespace Direct300.S5822
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20376459170 20379799882 67778247775 67789891725

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5822
