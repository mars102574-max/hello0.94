import Joins.G32
import Direct300.Search

namespace Direct300.S3109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11199730278 11203165153 36186875290 36198520299

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3109
