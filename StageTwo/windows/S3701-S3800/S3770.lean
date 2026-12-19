import Joins.G38
import Direct300.Search

namespace Direct300.S3770
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13460145773 13463551261 43884226520 43895871531

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3770
