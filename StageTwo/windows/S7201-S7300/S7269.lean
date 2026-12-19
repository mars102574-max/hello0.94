import Joins.G73
import Direct300.Search

namespace Direct300.S7269
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25186393101 25189701797 84627042567 84638686515

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7269
