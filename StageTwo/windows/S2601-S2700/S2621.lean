import Joins.G27
import Direct300.Search

namespace Direct300.S2621
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9517244856 9520706178 30504110685 30515755696

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2621
