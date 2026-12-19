import Joins.G11
import Direct300.Search

namespace Direct300.S1042
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3953459646 3957066964 12118622850 12130254821

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1042
