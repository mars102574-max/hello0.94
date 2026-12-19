import Joins.G05
import Direct300.Search

namespace Direct300.S0448
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1773227773 1776983612 5209232899 5220864866

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0448
