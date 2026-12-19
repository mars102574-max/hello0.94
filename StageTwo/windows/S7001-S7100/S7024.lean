import Joins.G71
import Direct300.Search

namespace Direct300.S7024
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24375162824 24378476426 81774274959 81785918909

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7024
