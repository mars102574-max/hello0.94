import Joins.G20
import Direct300.Search

namespace Direct300.S1982
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7292045391 7295550867 23062949663 23074594671

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1982
