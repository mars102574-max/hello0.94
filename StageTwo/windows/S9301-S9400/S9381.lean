import Joins.G94
import Direct300.Search

namespace Direct300.S9381
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32134550023 32137822663 109219063710 109230707658

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9381
