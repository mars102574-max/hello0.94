import Joins.G59
import Direct300.Search

namespace Direct300.S5837
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20426567224 20429907561 67952907015 67964550964

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5837
