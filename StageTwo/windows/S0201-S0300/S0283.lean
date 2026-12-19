import Joins.G03
import Direct300.Search

namespace Direct300.S0283
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1145864792 1149716064 3286590608 3298250875

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0283
