import Joins.G83
import Direct300.Search

namespace Direct300.S8241
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28393589273 28396880132 95944961386 95956605336

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8241
