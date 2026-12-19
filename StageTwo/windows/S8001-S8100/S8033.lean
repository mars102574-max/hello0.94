import Joins.G81
import Direct300.Search

namespace Direct300.S8033
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27708714278 27712008755 93523019910 93534663859

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8033
