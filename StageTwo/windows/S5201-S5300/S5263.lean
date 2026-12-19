import Joins.G53
import Direct300.Search

namespace Direct300.S5263
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18504943722 18508299194 61269280056 61280924005

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5263
