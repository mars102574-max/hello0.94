import Joins.G81
import Direct300.Search

namespace Direct300.S8046
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27751541103 27754835351 93674391252 93686035202

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8046
