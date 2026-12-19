import Joins.G84
import Direct300.Search

namespace Direct300.S8368
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28811391847 28814680545 97423742961 97435386909

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8368
