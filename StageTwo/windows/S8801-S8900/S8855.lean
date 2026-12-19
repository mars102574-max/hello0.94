import Joins.G89
import Direct300.Search

namespace Direct300.S8855
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30411031749 30414312479 103094346323 103105990273

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8855
