import Joins.G66
import Direct300.Search

namespace Direct300.S6560
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22835396120 22838719543 76371482437 76383126384

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6560
