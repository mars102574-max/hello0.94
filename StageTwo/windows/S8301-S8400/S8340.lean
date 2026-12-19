import Joins.G84
import Direct300.Search

namespace Direct300.S8340
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28719301440 28722590611 97097712379 97109356327

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8340
