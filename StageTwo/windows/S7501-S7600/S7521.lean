import Joins.G76
import Direct300.Search

namespace Direct300.S7521
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26019570550 26022874384 87561317816 87572961766

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7521
