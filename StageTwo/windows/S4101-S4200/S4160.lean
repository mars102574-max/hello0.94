import Joins.G42
import Direct300.Search

namespace Direct300.S4160
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14785352527 14788743197 48425780198 48437425207

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4160
