import Joins.G14
import Direct300.Search

namespace Direct300.S1340
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5022488878 5026058094 15586853608 15598498617

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1340
