import Joins.G54
import Direct300.Search

namespace Direct300.S5341
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18766587188 18769940501 62177508110 62189152060

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5341
