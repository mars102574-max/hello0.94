import Joins.G06
import Direct300.Search

namespace Direct300.S0565
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2210121654 2213835501 6570173342 6581805311

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0565
