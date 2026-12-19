import Joins.G58
import Direct300.Search

namespace Direct300.S5746
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20122491547 20125834173 66893307622 66904951571

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5746
