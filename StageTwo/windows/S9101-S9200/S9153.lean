import Joins.G92
import Direct300.Search

namespace Direct300.S9153
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31387995354 31391271439 106564243243 106575887193

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9153
