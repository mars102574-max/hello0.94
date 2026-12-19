import Joins.G34
import Direct300.Search

namespace Direct300.S3306
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11875467178 11878892634 38480942144 38492587156

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3306
