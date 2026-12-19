import Joins.G60
import Direct300.Search

namespace Direct300.S5983
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20913994846 20917331591 69652923628 69664567579

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5983
