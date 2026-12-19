import Joins.G15
import Direct300.Search

namespace Direct300.S1401
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5239988348 5243550201 16297199184 16308844194

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1401
