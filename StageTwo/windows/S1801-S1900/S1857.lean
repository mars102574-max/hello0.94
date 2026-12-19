import Joins.G19
import Direct300.Search

namespace Direct300.S1857
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6853210067 6856725996 21607323483 21618968493

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1857
