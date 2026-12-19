import Joins.G89
import Direct300.Search

namespace Direct300.S8815
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30279789516 30283070882 102628588345 102640232293

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8815
