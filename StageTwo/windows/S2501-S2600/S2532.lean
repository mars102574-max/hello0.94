import Joins.G26
import Direct300.Search

namespace Direct300.S2532
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9208945780 9212412501 29467704848 29479349858

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2532
