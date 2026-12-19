import Joins.G04
import Direct300.Search

namespace Direct300.S0318
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1280272092 1284101076 3694699927 3706360193

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0318
