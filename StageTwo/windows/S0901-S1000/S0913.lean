import Joins.G10
import Direct300.Search

namespace Direct300.S0913
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3486688239 3490318054 10618098769 10629730739

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0913
