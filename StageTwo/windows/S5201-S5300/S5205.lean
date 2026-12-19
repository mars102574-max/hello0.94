import Joins.G53
import Direct300.Search

namespace Direct300.S5205
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18310278411 18313635512 60593930990 60605574942

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5205
