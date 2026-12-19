import Joins.G22
import Direct300.Search

namespace Direct300.S2115
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7757581840 7761076956 24611735917 24623380926

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2115
