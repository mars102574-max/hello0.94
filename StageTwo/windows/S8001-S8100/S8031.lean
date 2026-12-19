import Joins.G81
import Direct300.Search

namespace Direct300.S8031
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27702125272 27705419784 93499732014 93511375963

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8031
