import Joins.G08
import Direct300.Search

namespace Direct300.S0740
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2855689764 2859355907 8605768025 8617399995

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0740
