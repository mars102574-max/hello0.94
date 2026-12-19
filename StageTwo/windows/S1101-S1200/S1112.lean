import Joins.G12
import Direct300.Search

namespace Direct300.S1112
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4205588891 4209185240 12932860723 12944492695

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1112
