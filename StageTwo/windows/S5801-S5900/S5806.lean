import Joins.G59
import Direct300.Search

namespace Direct300.S5806
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20323004376 20326345488 67591944586 67603588532

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5806
