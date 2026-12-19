import Joins.G83
import Direct300.Search

namespace Direct300.S8281
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28525210271 28528500445 96410719363 96422363311

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8281
