import Joins.G25
import Direct300.Search

namespace Direct300.S2412
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8792482497 8795956835 28070303716 28081948728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2412
