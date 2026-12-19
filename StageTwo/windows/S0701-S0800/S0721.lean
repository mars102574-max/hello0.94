import Joins.G08
import Direct300.Search

namespace Direct300.S0721
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2785987783 2789658472 8384760604 8396392572

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0721
