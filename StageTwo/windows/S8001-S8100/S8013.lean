import Joins.G81
import Direct300.Search

namespace Direct300.S8013
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27642821033 27646115863 93290140923 93301784872

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8013
