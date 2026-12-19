import Joins.G83
import Direct300.Search

namespace Direct300.S8233
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28367261784 28370552781 95851809790 95863453743

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8233
