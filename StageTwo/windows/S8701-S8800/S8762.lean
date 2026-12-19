import Joins.G88
import Direct300.Search

namespace Direct300.S8762
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30105854230 30109136445 102011459027 102023102978

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8762
