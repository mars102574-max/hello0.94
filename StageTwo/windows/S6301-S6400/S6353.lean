import Joins.G64
import Direct300.Search

namespace Direct300.S6353
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22146968975 22150297026 73961184909 73972828858

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6353
