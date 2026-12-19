import Joins.G81
import Direct300.Search

namespace Direct300.S8036
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27718597656 27721892080 93557951758 93569595708

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8036
