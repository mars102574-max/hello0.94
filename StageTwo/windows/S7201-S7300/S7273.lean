import Joins.G73
import Direct300.Search

namespace Direct300.S7273
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25199627768 25202936385 84673618363 84685262310

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7273
