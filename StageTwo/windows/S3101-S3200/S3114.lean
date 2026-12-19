import Joins.G32
import Direct300.Search

namespace Direct300.S3114
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11216904158 11220338786 36245100335 36256745346

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3114
