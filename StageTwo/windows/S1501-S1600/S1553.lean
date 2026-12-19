import Joins.G16
import Direct300.Search

namespace Direct300.S1553
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5780088199 5783633128 18067240618 18078885626

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1553
