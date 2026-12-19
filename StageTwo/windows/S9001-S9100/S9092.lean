import Joins.G91
import Direct300.Search

namespace Direct300.S9092
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31188125149 31191402171 105853962333 105865606281

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9092
