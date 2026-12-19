import Joins.G15
import Direct300.Search

namespace Direct300.S1408
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5264918848 5268479878 16378714251 16390359259

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1408
