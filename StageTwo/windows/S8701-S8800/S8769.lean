import Joins.G88
import Direct300.Search

namespace Direct300.S8769
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30128829393 30132111495 102092966672 102104610621

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8769
