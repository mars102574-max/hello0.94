import Joins.G60
import Direct300.Search

namespace Direct300.S5959
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20833905674 20837243003 69373468842 69385112793

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5959
