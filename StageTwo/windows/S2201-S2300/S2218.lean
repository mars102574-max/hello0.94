import Joins.G23
import Direct300.Search

namespace Direct300.S2218
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8117190515 8120678084 25811171885 25822816896

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2218
