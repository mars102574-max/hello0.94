import Joins.G35
import Direct300.Search

namespace Direct300.S3420
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12265674825 12269095104 39808473221 39820118228

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3420
