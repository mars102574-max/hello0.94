import Joins.G83
import Direct300.Search

namespace Direct300.S8263
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28465984210 28469274692 96201128274 96212772224

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8263
