import Joins.G63
import Direct300.Search

namespace Direct300.S6292
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21943914699 21947244145 73250903996 73262547946

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6292
