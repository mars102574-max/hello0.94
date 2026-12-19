import Joins.G86
import Direct300.Search

namespace Direct300.S8538
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29370229903 29373515763 99403214362 99414858308

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8538
