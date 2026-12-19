import Joins.G12
import Direct300.Search

namespace Direct300.S1120
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4234355453 4237950596 13025916481 13037548450

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1120
