import Joins.G73
import Direct300.Search

namespace Direct300.S7201
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24961355485 24964665525 83835254005 83846897956

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7201
