import Joins.G61
import Direct300.Search

namespace Direct300.S6088
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21264221331 21267555551 70875538317 70887182268

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6088
