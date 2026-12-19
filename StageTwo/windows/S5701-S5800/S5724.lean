import Joins.G58
import Direct300.Search

namespace Direct300.S5724
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20048947347 20052290532 66637140732 66648784680

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5724
