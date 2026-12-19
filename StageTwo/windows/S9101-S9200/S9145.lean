import Joins.G92
import Direct300.Search

namespace Direct300.S9145
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31361786123 31365062331 106471091648 106482735600

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9145
