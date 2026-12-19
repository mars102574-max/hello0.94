import Joins.G40
import Direct300.Search

namespace Direct300.S3925
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13987524785 13990924193 45689202983 45700847993

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3925
