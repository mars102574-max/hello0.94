import Joins.G40
import Direct300.Search

namespace Direct300.S3981
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14177832817 14181230092 46341323509 46352968518

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3981
