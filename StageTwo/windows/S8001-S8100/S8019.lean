import Joins.G81
import Direct300.Search

namespace Direct300.S8019
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27662589748 27665884472 93360004617 93371648567

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8019
