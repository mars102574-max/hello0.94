import Joins.G86
import Direct300.Search

namespace Direct300.S8543
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29386659042 29389944820 99461434110 99473078058

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8543
