import Joins.G20
import Direct300.Search

namespace Direct300.S1920
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7074546376 7078056944 22340959078 22352604088

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1920
