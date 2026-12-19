import Joins.G15
import Direct300.Search

namespace Direct300.S1409
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5268479878 5272040792 16390359259 16402004271

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1409
