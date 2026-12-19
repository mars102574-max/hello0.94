import Joins.G38
import Direct300.Search

namespace Direct300.S3754
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13405652506 13409058637 43697906370 43709551380

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3754
