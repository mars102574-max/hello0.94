import Joins.G20
import Direct300.Search

namespace Direct300.S1908
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7032413026 7035924600 22201218965 22212863973

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1908
