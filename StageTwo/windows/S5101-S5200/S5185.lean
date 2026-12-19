import Joins.G52
import Direct300.Search

namespace Direct300.S5185
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18243130470 18246488136 60361052004 60372695952

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5185
