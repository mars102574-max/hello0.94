import Joins.G17
import Direct300.Search

namespace Direct300.S1606
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5967826114 5971365564 18684426117 18696071126

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1606
