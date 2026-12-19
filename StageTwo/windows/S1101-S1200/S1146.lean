import Joins.G12
import Direct300.Search

namespace Direct300.S1146
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4327780791 4331372080 13328347691 13339979660

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1146
