import Joins.G91
import Direct300.Search

namespace Direct300.S9098
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31207787051 31211063981 105923826027 105935469977

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9098
