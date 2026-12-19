import Joins.G38
import Direct300.Search

namespace Direct300.S3713
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13265966316 13269374109 43220460981 43232105993

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3713
