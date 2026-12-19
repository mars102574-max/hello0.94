import Joins.G77
import Direct300.Search

namespace Direct300.S7683
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26554546494 26557847294 89447637619 89459281567

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7683
