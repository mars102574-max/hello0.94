import Joins.G01
import Direct300.Search

namespace Direct300.S0061
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 266420822 270516888 702295215 713749493

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0061
