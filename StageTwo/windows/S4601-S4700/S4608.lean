import Joins.G47
import Direct300.Search

namespace Direct300.S4608
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16300825631 16304200733 53642493194 53654137145

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4608
