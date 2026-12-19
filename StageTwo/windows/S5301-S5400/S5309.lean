import Joins.G54
import Direct300.Search

namespace Direct300.S5309
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18659266644 18662620839 61804901728 61816545679

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5309
