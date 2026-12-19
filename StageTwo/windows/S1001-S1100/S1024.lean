import Joins.G11
import Direct300.Search

namespace Direct300.S1024
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3888499987 3892110255 11909247398 11920879368

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1024
