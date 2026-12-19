import Joins.G70
import Direct300.Search

namespace Direct300.S6980
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24229344089 24232658591 81261941187 81273585134

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6980
