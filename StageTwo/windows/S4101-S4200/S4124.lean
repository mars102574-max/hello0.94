import Joins.G42
import Direct300.Search

namespace Direct300.S4124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14663264321 14666656295 48006559859 48018204870

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4124
