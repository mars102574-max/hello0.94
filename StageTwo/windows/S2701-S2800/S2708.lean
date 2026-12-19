import Joins.G28
import Direct300.Search

namespace Direct300.S2708
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9818159699 9821615932 31517226506 31528871516

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2708
