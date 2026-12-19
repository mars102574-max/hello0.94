import Joins.G12
import Direct300.Search

namespace Direct300.S1102
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4169617059 4173214928 12816541027 12828172998

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1102
