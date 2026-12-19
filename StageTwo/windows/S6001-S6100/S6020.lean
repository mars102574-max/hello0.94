import Joins.G61
import Direct300.Search

namespace Direct300.S6020
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21037438273 21040774123 70083749755 70095393705

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6020
