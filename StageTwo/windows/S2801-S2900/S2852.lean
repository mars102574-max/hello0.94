import Joins.G29
import Direct300.Search

namespace Direct300.S2852
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10315276660 10318724849 33194107864 33205752873

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2852
