import Joins.G39
import Direct300.Search

namespace Direct300.S3812
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13603141875 13606545689 44373316916 44384961925

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3812
