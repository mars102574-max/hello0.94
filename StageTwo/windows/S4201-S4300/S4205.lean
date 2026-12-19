import Joins.G43
import Direct300.Search

namespace Direct300.S4205
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14937897162 14941286220 48949805622 48961450630

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4205
