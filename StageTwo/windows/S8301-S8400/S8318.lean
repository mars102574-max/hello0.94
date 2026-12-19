import Joins.G84
import Direct300.Search

namespace Direct300.S8318
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28646935379 28650224923 96841545492 96853189439

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8318
