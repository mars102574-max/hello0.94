import Joins.G85
import Direct300.Search

namespace Direct300.S8483
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29189482073 29192768845 98762797144 98774441093

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8483
