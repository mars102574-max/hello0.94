import Joins.G64
import Direct300.Search

namespace Direct300.S6377
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22226835928 22230163434 74240639694 74252283643

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6377
