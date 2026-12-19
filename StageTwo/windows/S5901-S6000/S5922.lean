import Joins.G60
import Direct300.Search

namespace Direct300.S5922
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20710407326 20713745560 68942642716 68954286665

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5922
