import Joins.G43
import Direct300.Search

namespace Direct300.S4202
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14927729773 14931118938 48914870595 48926515603

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4202
