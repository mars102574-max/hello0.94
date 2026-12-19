import Joins.G92
import Direct300.Search

namespace Direct300.S9106
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31234002058 31237278865 106016977622 106028621573

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9106
