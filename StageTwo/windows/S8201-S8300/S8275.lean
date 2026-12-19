import Joins.G83
import Direct300.Search

namespace Direct300.S8275
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28505468866 28508759143 96340855669 96352499618

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8275
