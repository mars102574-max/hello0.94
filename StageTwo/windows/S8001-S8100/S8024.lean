import Joins.G81
import Direct300.Search

namespace Direct300.S8024
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27679063192 27682357828 93418224366 93429868316

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8024
