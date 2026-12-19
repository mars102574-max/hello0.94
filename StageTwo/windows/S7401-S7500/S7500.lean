import Joins.G75
import Direct300.Search

namespace Direct300.S7500
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25950185659 25953489891 87316794879 87328438827

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7500
