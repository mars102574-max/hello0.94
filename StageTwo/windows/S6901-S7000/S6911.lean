import Joins.G70
import Direct300.Search

namespace Direct300.S6911
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24000593612 24003909540 80458508677 80470152627

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6911
