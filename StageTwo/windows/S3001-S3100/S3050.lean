import Joins.G31
import Direct300.Search

namespace Direct300.S3050
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10996984528 11000422351 35499819732 35511464742

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3050
