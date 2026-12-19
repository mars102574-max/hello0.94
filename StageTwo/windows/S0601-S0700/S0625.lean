import Joins.G07
import Direct300.Search

namespace Direct300.S0625
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2432412052 2436107916 7268091520 7279723490

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0625
