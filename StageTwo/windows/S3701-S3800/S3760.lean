import Joins.G38
import Direct300.Search

namespace Direct300.S3760
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13426088687 13429494576 43767776426 43779421434

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3760
