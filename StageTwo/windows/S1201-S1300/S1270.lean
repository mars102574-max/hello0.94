import Joins.G13
import Direct300.Search

namespace Direct300.S1270
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4772330334 4775908464 14771702950 14783347957

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1270
