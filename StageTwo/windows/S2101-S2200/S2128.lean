import Joins.G22
import Direct300.Search

namespace Direct300.S2128
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7803012494 7806506635 24763121039 24774766047

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2128
