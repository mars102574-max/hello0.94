import Joins.G20
import Direct300.Search

namespace Direct300.S1990
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7320086945 7323591777 23156109737 23167754746

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1990
