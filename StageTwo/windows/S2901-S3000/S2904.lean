import Joins.G30
import Direct300.Search

namespace Direct300.S2904
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10494510943 10497956336 33799648353 33811293365

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2904
