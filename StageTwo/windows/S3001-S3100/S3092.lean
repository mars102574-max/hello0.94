import Joins.G31
import Direct300.Search

namespace Direct300.S3092
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11141329825 11144765543 35988910128 36000555138

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3092
