import Joins.G25
import Direct300.Search

namespace Direct300.S2445
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8907101387 8910573589 28454589029 28466234037

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2445
