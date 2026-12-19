import Joins.G23
import Direct300.Search

namespace Direct300.S2214
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8103239526 8106727381 25764591848 25776236860

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2214
