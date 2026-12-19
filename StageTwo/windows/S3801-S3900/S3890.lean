import Joins.G39
import Direct300.Search

namespace Direct300.S3890
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13868521254 13871922011 45281627652 45293272659

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3890
