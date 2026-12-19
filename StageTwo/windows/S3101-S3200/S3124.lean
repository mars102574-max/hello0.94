import Joins.G32
import Direct300.Search

namespace Direct300.S3124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11251248217 11254682352 36361550428 36373195438

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3124
