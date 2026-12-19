import Joins.G21
import Direct300.Search

namespace Direct300.S2020
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7425197136 7428699577 23505460019 23517105029

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2020
