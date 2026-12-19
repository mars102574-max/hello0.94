import Joins.G79
import Direct300.Search

namespace Direct300.S7823
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27016479616 27019777850 91077790535 91089434483

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7823
