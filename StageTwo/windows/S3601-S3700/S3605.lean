import Joins.G37
import Direct300.Search

namespace Direct300.S3605
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12897682210 12901094476 41962799965 41974444974

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3605
