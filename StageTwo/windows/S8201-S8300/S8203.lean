import Joins.G83
import Direct300.Search

namespace Direct300.S8203
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28268523902 28271815414 95502491310 95514135259

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8203
