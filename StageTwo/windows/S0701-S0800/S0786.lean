import Joins.G08
import Direct300.Search

namespace Direct300.S0786
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3024093438 3027749081 9140838628 9152470599

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0786
