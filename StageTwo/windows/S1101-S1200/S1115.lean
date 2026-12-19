import Joins.G12
import Direct300.Search

namespace Direct300.S1115
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4216377483 4219973378 12967756632 12979388602

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1115
