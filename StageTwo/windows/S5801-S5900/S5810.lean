import Joins.G59
import Direct300.Search

namespace Direct300.S5810
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20336368675 20339709688 67638520380 67650164332

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5810
