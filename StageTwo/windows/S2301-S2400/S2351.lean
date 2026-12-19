import Joins.G24
import Direct300.Search

namespace Direct300.S2351
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8580423505 8583901874 27359958141 27371603151

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2351
