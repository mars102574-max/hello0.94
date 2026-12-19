import Joins.G70
import Direct300.Search

namespace Direct300.S6930
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24063592692 24066908225 80679743717 80691387664

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6930
