import Joins.G11
import Direct300.Search

namespace Direct300.S1016
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3859611866 3863223464 11816191641 11827823612

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1016
