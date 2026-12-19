import Joins.G24
import Direct300.Search

namespace Direct300.S2380
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8681269115 8684745553 27697663415 27709308423

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2380
