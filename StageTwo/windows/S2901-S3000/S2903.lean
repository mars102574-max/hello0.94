import Joins.G30
import Direct300.Search

namespace Direct300.S2903
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10491065498 10494510943 33788003347 33799648353

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2903
