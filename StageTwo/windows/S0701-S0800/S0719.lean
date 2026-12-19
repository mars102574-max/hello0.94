import Joins.G08
import Direct300.Search

namespace Direct300.S0719
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2778645674 2782316850 8361496666 8373128634

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0719
