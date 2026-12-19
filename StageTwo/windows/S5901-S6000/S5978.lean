import Joins.G60
import Direct300.Search

namespace Direct300.S5978
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20897310757 20900647624 69594703880 69606347832

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5978
