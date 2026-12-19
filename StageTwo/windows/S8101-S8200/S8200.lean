import Joins.G82
import Direct300.Search

namespace Direct300.S8200
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28258649261 28261940825 95467559462 95479203410

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8200
