import Joins.G38
import Direct300.Search

namespace Direct300.S3788
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13521438429 13524843197 44093836688 44105481698

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3788
