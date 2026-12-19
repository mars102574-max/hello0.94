import Joins.G81
import Direct300.Search

namespace Direct300.S8010
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27632936436 27636231319 93255209073 93266853022

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8010
