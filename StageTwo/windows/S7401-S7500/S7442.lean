import Joins.G75
import Direct300.Search

namespace Direct300.S7442
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25758507587 25761812925 86641445813 86653089760

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7442
