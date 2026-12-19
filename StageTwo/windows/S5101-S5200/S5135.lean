import Joins.G52
import Direct300.Search

namespace Direct300.S5135
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18075210877 18078569969 59778854532 59790498483

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5135
