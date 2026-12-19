import Joins.G67
import Direct300.Search

namespace Direct300.S6668
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23194199660 23197520732 77629028971 77640672923

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6668
