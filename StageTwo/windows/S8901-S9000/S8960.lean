import Joins.G90
import Direct300.Search

namespace Direct300.S8960
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30755422110 30758701184 104316961010 104328604959

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8960
