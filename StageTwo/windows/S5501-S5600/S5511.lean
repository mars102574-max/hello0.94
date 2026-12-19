import Joins.G56
import Direct300.Search

namespace Direct300.S5511
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19336260354 19339609077 64156979510 64168623458

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5511
