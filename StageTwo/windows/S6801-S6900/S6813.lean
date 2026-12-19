import Joins.G69
import Direct300.Search

namespace Direct300.S6813
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23675531454 23678849432 79317401637 79329045586

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6813
