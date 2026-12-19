import Joins.G31
import Direct300.Search

namespace Direct300.S3069
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11062294545 11065731412 35721074911 35732719922

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3069
