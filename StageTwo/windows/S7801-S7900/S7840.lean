import Joins.G79
import Direct300.Search

namespace Direct300.S7840
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27072547132 27075845058 91275737677 91287381626

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7840
