import Joins.G52
import Direct300.Search

namespace Direct300.S5126
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18044977763 18048337112 59674058989 59685702936

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5126
