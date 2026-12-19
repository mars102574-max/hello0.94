import Joins.G23
import Direct300.Search

namespace Direct300.S2211
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8092775533 8096263602 25729656822 25741301829

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2211
