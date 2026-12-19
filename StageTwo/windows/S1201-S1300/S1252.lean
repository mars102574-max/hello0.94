import Joins.G13
import Direct300.Search

namespace Direct300.S1252
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4707901440 4711481949 14562092780 14573737787

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1252
