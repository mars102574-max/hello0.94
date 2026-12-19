import Joins.G77
import Direct300.Search

namespace Direct300.S7641
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26415896129 26419197709 88958591744 88970235692

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7641
