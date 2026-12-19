import Joins.G88
import Direct300.Search

namespace Direct300.S8725
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29984400998 29987683808 101580632899 101592276850

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8725
