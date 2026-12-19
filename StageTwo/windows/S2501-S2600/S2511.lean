import Joins.G26
import Direct300.Search

namespace Direct300.S2511
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9136130317 9139598342 29223159651 29234804660

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2511
