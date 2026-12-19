import Joins.G60
import Direct300.Search

namespace Direct300.S5948
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20797193446 20800531044 69245385399 69257029350

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5948
