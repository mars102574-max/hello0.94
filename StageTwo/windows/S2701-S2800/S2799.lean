import Joins.G28
import Direct300.Search

namespace Direct300.S2799
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10132444381 10135895478 32576922365 32588567374

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2799
