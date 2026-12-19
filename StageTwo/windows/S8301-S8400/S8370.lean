import Joins.G84
import Direct300.Search

namespace Direct300.S8370
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28817969227 28821257891 97447030862 97458674810

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8370
