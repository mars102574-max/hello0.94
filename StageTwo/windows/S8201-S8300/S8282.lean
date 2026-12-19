import Joins.G83
import Direct300.Search

namespace Direct300.S8282
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28528500445 28531790603 96422363311 96434007263

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8282
