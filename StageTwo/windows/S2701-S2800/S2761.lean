import Joins.G28
import Direct300.Search

namespace Direct300.S2761
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10001261407 10004714626 32134412007 32146057016

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2761
