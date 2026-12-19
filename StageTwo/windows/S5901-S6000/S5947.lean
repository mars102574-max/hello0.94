import Joins.G60
import Direct300.Search

namespace Direct300.S5947
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20793855825 20797193446 69233741451 69245385399

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5947
