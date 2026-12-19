import Joins.G90
import Direct300.Search

namespace Direct300.S8932
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30663601663 30666881177 103990930426 104002574377

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8932
