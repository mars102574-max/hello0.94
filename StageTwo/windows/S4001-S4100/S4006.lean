import Joins.G41
import Direct300.Search

namespace Direct300.S4006
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14262753381 14266149714 46632448747 46644093755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4006
