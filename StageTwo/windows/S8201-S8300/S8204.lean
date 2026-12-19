import Joins.G83
import Direct300.Search

namespace Direct300.S8204
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28271815414 28275106909 95514135259 95525779207

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8204
