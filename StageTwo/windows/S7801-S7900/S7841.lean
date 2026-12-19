import Joins.G79
import Direct300.Search

namespace Direct300.S7841
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27075845058 27079142966 91287381626 91299025576

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7841
