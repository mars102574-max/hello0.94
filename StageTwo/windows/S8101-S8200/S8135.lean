import Joins.G82
import Direct300.Search

namespace Direct300.S8135
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28044660485 28047953175 94710702751 94722346699

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8135
