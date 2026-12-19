import Joins.G81
import Direct300.Search

namespace Direct300.S8086
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27883297307 27886590853 94140149228 94151793179

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8086
