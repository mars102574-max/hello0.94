import Joins.G90
import Direct300.Search

namespace Direct300.S8905
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30575048844 30578328783 103676543791 103688187740

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8905
