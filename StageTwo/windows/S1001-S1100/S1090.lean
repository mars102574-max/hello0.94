import Joins.G11
import Direct300.Search

namespace Direct300.S1090
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4126430672 4130030385 12676957391 12688589362

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1090
