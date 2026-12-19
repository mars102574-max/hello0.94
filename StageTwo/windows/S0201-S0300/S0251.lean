import Joins.G03
import Direct300.Search

namespace Direct300.S0251
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1022249354 1026123832 2913462086 2925122354

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0251
