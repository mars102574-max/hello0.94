import Joins.G16
import Direct300.Search

namespace Direct300.S1535
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5716261381 5719808218 17857630448 17869275457

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1535
