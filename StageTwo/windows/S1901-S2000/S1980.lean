import Joins.G20
import Direct300.Search

namespace Direct300.S1980
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7285034196 7288539834 23039659644 23051304654

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1980
