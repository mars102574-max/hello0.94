import Joins.G83
import Direct300.Search

namespace Direct300.S8292
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28561401252 28564691239 96538802806 96550446757

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8292
