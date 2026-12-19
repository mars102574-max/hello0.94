import Joins.G18
import Direct300.Search

namespace Direct300.S1756
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6497645774 6501170725 20431177531 20442822542

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1756
