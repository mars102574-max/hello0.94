import Joins.G52
import Direct300.Search

namespace Direct300.S5101
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17960984670 17964344740 59382960251 59394604202

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5101
