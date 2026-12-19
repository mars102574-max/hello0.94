import Joins.G89
import Direct300.Search

namespace Direct300.S8891
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30529128043 30532408203 103513528500 103525172450

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8891
