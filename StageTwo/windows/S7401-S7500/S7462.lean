import Joins.G75
import Direct300.Search

namespace Direct300.S7462
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25824610728 25827915684 86874324801 86885968750

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7462
