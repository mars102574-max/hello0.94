import Joins.G87
import Direct300.Search

namespace Direct300.S8632
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29679028940 29682313258 100497745604 100509389554

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8632
