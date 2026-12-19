import Joins.G61
import Direct300.Search

namespace Direct300.S6022
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21044109949 21047445750 70107037657 70118681605

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6022
