import Joins.G75
import Direct300.Search

namespace Direct300.S7454
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25798170390 25801475499 86781173206 86792817155

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7454
