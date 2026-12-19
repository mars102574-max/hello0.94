import Joins.G88
import Direct300.Search

namespace Direct300.S8765
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30115700825 30118982991 102046390876 102058034824

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8765
