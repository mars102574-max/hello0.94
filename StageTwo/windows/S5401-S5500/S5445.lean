import Joins.G55
import Direct300.Search

namespace Direct300.S5445
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19115185666 19118536153 63388478848 63400122799

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5445
