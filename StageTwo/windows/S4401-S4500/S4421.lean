import Joins.G45
import Direct300.Search

namespace Direct300.S4421
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15669106481 15672487747 51465074656 51476718606

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4421
