import Joins.G86
import Direct300.Search

namespace Direct300.S8506
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29265073627 29268360017 99030607978 99042251928

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8506
