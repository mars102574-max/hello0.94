import Joins.G93
import Direct300.Search

namespace Direct300.S9284
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31817032779 31820306873 108089600618 108101244565

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9284
