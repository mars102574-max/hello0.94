import Joins.G29
import Direct300.Search

namespace Direct300.S2823
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10215255460 10218705233 32856402591 32868047600

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2823
