import Joins.G03
import Direct300.Search

namespace Direct300.S0212
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 870502016 874409629 2458711702 2470371969

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0212
