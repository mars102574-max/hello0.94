import Joins.G74
import Direct300.Search

namespace Direct300.S7379
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25550232486 25553539038 85907876998 85919520949

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7379
