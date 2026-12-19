import Joins.G90
import Direct300.Search

namespace Direct300.S8978
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30814443050 30817721843 104526552099 104538196050

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8978
