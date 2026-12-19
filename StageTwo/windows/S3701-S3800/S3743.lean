import Joins.G38
import Direct300.Search

namespace Direct300.S3743
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13368182404 13371588979 43569811265 43581456275

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3743
