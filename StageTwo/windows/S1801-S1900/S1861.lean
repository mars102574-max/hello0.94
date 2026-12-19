import Joins.G19
import Direct300.Search

namespace Direct300.S1861
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6867273263 6870788845 21653903522 21665548529

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1861
