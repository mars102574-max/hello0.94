import Joins.G61
import Direct300.Search

namespace Direct300.S6023
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21047445750 21050781527 70118681605 70130325555

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6023
