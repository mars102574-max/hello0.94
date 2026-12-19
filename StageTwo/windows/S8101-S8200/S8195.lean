import Joins.G82
import Direct300.Search

namespace Direct300.S8195
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28242191181 28245482832 95409339713 95420983664

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8195
