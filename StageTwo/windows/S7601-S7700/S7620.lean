import Joins.G77
import Direct300.Search

namespace Direct300.S7620
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26346558640 26349860612 88714068806 88725712756

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7620
