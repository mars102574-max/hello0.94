import Joins.G31
import Direct300.Search

namespace Direct300.S3051
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11000422351 11003860123 35511464742 35523109751

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3051
