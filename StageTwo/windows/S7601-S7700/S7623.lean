import Joins.G77
import Direct300.Search

namespace Direct300.S7623
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26356464499 26359766415 88749000653 88760644603

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7623
