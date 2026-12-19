import Joins.G53
import Direct300.Search

namespace Direct300.S5286
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18582112530 18585467361 61537090894 61548734841

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5286
