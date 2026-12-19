import Joins.G52
import Direct300.Search

namespace Direct300.S5136
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18078569969 18081929032 59790498483 59802142433

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5136
