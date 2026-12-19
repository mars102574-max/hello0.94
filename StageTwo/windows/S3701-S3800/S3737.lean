import Joins.G38
import Direct300.Search

namespace Direct300.S3737
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13347742107 13351148924 43499941209 43511586217

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3737
