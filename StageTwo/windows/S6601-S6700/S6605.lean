import Joins.G67
import Direct300.Search

namespace Direct300.S6605
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22984928480 22988250919 76895460159 76907104109

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6605
