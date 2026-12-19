import Joins.G15
import Direct300.Search

namespace Direct300.S1421
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5311203132 5314762646 16530099374 16541744381

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1421
