import Joins.G89
import Direct300.Search

namespace Direct300.S8893
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30535688347 30538968475 103536816399 103548460348

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8893
