import Joins.G83
import Direct300.Search

namespace Direct300.S8283
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28531790603 28535080743 96434007263 96445651210

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8283
