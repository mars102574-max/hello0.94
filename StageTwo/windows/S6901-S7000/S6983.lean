import Joins.G70
import Direct300.Search

namespace Direct300.S6983
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24239287535 24242601977 81296873033 81308516985

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6983
