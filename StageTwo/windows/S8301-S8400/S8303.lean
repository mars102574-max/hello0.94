import Joins.G84
import Direct300.Search

namespace Direct300.S8303
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28597590171 28600879970 96666886250 96678530197

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8303
