import Joins.G20
import Direct300.Search

namespace Direct300.S1955
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7197366862 7200874534 22748534409 22760179418

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1955
