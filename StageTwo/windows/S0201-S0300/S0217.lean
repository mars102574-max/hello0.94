import Joins.G03
import Direct300.Search

namespace Direct300.S0217
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 890030817 893933821 2517013034 2528673298

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0217
