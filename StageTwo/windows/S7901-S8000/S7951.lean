import Joins.G80
import Direct300.Search

namespace Direct300.S7951
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27438506927 27441802858 92568216060 92579860008

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7951
