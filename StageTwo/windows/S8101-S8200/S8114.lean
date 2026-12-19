import Joins.G82
import Direct300.Search

namespace Direct300.S8114
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27975509969 27978803025 94466179814 94477823763

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8114
