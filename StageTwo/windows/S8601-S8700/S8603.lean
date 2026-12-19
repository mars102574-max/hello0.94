import Joins.G87
import Direct300.Search

namespace Direct300.S8603
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29583776609 29587061401 100160071071 100171715021

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8603
