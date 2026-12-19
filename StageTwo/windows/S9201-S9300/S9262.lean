import Joins.G93
import Direct300.Search

namespace Direct300.S9262
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31744998879 31748273306 107833433730 107845077681

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9262
