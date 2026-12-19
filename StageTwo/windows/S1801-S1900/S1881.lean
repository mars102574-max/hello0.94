import Joins.G19
import Direct300.Search

namespace Direct300.S1881
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6937568550 6941082414 21886803709 21898448719

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1881
