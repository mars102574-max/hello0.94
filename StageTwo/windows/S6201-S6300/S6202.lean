import Joins.G63
import Direct300.Search

namespace Direct300.S6202
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21644169945 21647501476 72202948549 72214592498

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6202
