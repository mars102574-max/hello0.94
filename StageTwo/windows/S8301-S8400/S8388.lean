import Joins.G84
import Direct300.Search

namespace Direct300.S8388
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28877162607 28880450968 97656621949 97668265898

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8388
