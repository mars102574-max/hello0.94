import Joins.G60
import Direct300.Search

namespace Direct300.S5982
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20910658077 20913994846 69641279679 69652923628

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5982
