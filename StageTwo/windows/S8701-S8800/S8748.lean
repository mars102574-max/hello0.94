import Joins.G88
import Direct300.Search

namespace Direct300.S8748
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30059901543 30063183983 101848443735 101860087686

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8748
