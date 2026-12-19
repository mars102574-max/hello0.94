import Joins.G90
import Direct300.Search

namespace Direct300.S8928
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30650483451 30653763028 103944354628 103955998579

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8928
