import Joins.G41
import Direct300.Search

namespace Direct300.S4049
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14408761952 14412156681 47133184150 47144829161

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4049
