import Joins.G59
import Direct300.Search

namespace Direct300.S5870
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20536785213 20540124730 68337157346 68348801297

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5870
