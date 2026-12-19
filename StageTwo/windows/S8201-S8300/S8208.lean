import Joins.G83
import Direct300.Search

namespace Direct300.S8208
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28284981292 28288272718 95560711058 95572355006

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8208
