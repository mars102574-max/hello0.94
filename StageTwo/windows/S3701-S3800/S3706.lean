import Joins.G38
import Direct300.Search

namespace Direct300.S3706
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13242110628 13245518706 43138945918 43150590927

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3706
