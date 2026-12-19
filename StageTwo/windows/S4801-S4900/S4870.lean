import Joins.G49
import Direct300.Search

namespace Direct300.S4870
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17184022100 17187389007 56693207941 56704851891

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4870
