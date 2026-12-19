import Joins.G15
import Direct300.Search

namespace Direct300.S1468
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5478376372 5481930530 17077414816 17089059825

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1468
