import Joins.G48
import Direct300.Search

namespace Direct300.S4800
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16948262782 16951631831 55878131480 55889775431

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4800
