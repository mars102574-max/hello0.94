import Joins.G81
import Direct300.Search

namespace Direct300.S8070
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27830598197 27833892023 93953846040 93965489989

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8070
