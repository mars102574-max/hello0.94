import Joins.G91
import Direct300.Search

namespace Direct300.S9031
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30988197553 30991475519 105143681417 105155325366

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9031
