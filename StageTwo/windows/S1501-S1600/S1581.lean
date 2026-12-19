import Joins.G16
import Direct300.Search

namespace Direct300.S1581
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5879306677 5882848687 18393300880 18404945890

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1581
