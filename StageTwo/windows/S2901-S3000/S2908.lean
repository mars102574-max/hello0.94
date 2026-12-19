import Joins.G30
import Direct300.Search

namespace Direct300.S2908
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10508292194 10511737374 33846228392 33857873403

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2908
