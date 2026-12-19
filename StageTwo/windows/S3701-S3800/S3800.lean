import Joins.G38
import Direct300.Search

namespace Direct300.S3800
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13562293015 13565697305 44233576803 44245221812

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3800
