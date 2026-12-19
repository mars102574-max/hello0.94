import Joins.G38
import Direct300.Search

namespace Direct300.S3708
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13248926743 13252334739 43162235936 43173880945

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3708
