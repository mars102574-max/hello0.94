import Joins.G81
import Direct300.Search

namespace Direct300.S8047
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27754835351 27758129581 93686035202 93697679150

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8047
