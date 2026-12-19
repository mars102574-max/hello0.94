import Joins.G61
import Direct300.Search

namespace Direct300.S6035
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21087473487 21090808976 70258408996 70270052948

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6035
