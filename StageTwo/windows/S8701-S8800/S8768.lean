import Joins.G88
import Direct300.Search

namespace Direct300.S8768
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30125547275 30128829393 102081322723 102092966672

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8768
