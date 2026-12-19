import Joins.G52
import Direct300.Search

namespace Direct300.S5158
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18152462744 18155821178 60046665370 60058309319

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5158
