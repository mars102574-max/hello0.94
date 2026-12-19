import Joins.G62
import Direct300.Search

namespace Direct300.S6198
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21630843588 21634175212 72156372752 72168016700

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6198
