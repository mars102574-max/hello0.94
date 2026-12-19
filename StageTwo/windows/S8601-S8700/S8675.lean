import Joins.G87
import Direct300.Search

namespace Direct300.S8675
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29820239913 29823523531 100998435431 101010079378

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8675
