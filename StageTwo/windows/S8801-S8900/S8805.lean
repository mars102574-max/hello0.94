import Joins.G89
import Direct300.Search

namespace Direct300.S8805
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30246974976 30250256501 102512148853 102523792800

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8805
