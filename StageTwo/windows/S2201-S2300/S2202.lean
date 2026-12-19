import Joins.G23
import Direct300.Search

namespace Direct300.S2202
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8061379679 8064868395 25624851736 25636496746

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2202
