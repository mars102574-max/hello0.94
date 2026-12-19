import Joins.G47
import Direct300.Search

namespace Direct300.S4604
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16287324903 16290700133 53595917399 53607561347

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4604
