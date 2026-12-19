import Joins.G39
import Direct300.Search

namespace Direct300.S3850
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13732459050 13735861367 44815827274 44827472285

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3850
