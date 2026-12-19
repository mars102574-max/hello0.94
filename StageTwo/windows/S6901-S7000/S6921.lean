import Joins.G70
import Direct300.Search

namespace Direct300.S6921
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24033751955 24037067676 80574948170 80586592122

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6921
