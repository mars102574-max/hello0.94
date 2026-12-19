import Joins.G24
import Direct300.Search

namespace Direct300.S2310
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8437752297 8441233440 26882512754 26894157762

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2310
