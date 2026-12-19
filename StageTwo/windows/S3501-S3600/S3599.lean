import Joins.G36
import Direct300.Search

namespace Direct300.S3599
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12877207728 12880620247 41892929908 41904574917

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3599
