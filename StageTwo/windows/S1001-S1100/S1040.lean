import Joins.G11
import Direct300.Search

namespace Direct300.S1040
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3946244524 3949852167 12095358911 12106990883

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1040
