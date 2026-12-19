import Joins.G11
import Direct300.Search

namespace Direct300.S1059
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4014762082 4018366663 12316366335 12327998303

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1059
