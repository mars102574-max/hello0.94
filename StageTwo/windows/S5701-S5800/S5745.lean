import Joins.G58
import Direct300.Search

namespace Direct300.S5745
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20119148895 20122491547 66881663670 66893307622

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5745
