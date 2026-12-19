import Joins.G17
import Direct300.Search

namespace Direct300.S1614
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5996138877 5999677517 18777586193 18789231203

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1614
