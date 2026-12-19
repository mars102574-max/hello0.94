import Joins.G63
import Direct300.Search

namespace Direct300.S6248
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21797396265 21800726726 72738570221 72750214170

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6248
