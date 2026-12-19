import Joins.G77
import Direct300.Search

namespace Direct300.S7646
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26432403843 26435705331 89016811489 89028455442

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7646
