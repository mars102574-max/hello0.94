import Joins.G94
import Direct300.Search

namespace Direct300.S9327
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31957805256 31961078704 108590290440 108601934391

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9327
