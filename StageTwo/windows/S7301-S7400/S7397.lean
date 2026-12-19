import Joins.G74
import Direct300.Search

namespace Direct300.S7397
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25609747460 25613053664 86117468090 86129112040

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7397
