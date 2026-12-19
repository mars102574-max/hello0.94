import Joins.G32
import Direct300.Search

namespace Direct300.S3180
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11443484514 11446915921 37013670956 37025315965

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3180
