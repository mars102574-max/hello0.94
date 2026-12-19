import Joins.G27
import Direct300.Search

namespace Direct300.S2685
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9738650435 9742107996 31249391291 31261036301

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2685
