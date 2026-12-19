import Joins.G24
import Direct300.Search

namespace Direct300.S2309
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8434271086 8437752297 26870867747 26882512754

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2309
