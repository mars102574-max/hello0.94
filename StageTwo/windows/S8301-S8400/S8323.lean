import Joins.G84
import Direct300.Search

namespace Direct300.S8323
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28663382932 28666672392 96899765239 96911409189

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8323
