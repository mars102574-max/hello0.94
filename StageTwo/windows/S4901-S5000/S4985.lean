import Joins.G50
import Direct300.Search

namespace Direct300.S4985
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17571019084 17574382544 58032262123 58043906073

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4985
