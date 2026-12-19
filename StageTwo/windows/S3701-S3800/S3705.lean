import Joins.G38
import Direct300.Search

namespace Direct300.S3705
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13238702509 13242110628 43127300908 43138945918

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3705
