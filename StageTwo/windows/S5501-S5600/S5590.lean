import Joins.G56
import Direct300.Search

namespace Direct300.S5590
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19600728141 19604074784 65076851511 65088495462

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5590
