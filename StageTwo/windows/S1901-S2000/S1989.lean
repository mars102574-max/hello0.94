import Joins.G20
import Direct300.Search

namespace Direct300.S1989
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7316582033 7320086945 23144464729 23156109737

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1989
