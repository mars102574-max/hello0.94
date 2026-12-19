import Joins.G81
import Direct300.Search

namespace Direct300.S8054
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27777894593 27781188700 93767542848 93779186798

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8054
