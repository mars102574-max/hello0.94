import Joins.G11
import Direct300.Search

namespace Direct300.S1080
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4090425013 4094026280 12560637695 12572269667

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1080
