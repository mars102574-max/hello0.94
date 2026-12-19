import Joins.G22
import Direct300.Search

namespace Direct300.S2101
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7708642300 7712138473 24448705783 24460350793

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2101
