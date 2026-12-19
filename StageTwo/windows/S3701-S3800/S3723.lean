import Joins.G38
import Direct300.Search

namespace Direct300.S3723
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13300042407 13303449792 43336911076 43348556085

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3723
