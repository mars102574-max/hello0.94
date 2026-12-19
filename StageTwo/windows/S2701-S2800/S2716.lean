import Joins.G28
import Direct300.Search

namespace Direct300.S2716
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9845807955 9849263728 31610386584 31622031591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2716
