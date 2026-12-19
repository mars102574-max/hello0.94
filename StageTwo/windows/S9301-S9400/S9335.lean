import Joins.G94
import Direct300.Search

namespace Direct300.S9335
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31983992420 31987265748 108683442037 108695085987

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9335
