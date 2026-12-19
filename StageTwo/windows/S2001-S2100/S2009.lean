import Joins.G21
import Direct300.Search

namespace Direct300.S2009
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7386665059 7390168372 23377364917 23389009927

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2009
