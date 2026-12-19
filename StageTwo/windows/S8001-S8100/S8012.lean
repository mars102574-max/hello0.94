import Joins.G81
import Direct300.Search

namespace Direct300.S8012
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27639526185 27642821033 93278496974 93290140923

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8012
