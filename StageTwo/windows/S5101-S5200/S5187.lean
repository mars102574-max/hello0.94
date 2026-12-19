import Joins.G52
import Direct300.Search

namespace Direct300.S5187
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18249845774 18253203383 60384339904 60395983851

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5187
