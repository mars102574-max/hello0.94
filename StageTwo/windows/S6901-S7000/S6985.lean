import Joins.G70
import Direct300.Search

namespace Direct300.S6985
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24245916397 24249230797 81320160933 81331804881

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6985
