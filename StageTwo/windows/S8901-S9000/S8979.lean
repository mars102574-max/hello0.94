import Joins.G90
import Direct300.Search

namespace Direct300.S8979
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30817721843 30821000620 104538196050 104549839999

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8979
