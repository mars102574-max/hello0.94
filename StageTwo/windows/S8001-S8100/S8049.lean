import Joins.G81
import Direct300.Search

namespace Direct300.S8049
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27761423794 27764717989 93709323101 93720967050

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8049
