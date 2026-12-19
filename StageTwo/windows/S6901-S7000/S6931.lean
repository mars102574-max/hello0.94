import Joins.G70
import Direct300.Search

namespace Direct300.S6931
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24066908225 24070223739 80691387664 80703031617

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6931
