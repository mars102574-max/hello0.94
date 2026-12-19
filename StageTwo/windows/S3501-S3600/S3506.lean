import Joins.G36
import Direct300.Search

namespace Direct300.S3506
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12559657367 12563073865 40809944030 40821589042

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3506
