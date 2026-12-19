import Joins.G75
import Direct300.Search

namespace Direct300.S7455
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25801475499 25804780589 86792817155 86804461104

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7455
