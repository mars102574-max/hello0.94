import Joins.G89
import Direct300.Search

namespace Direct300.S8813
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30273226736 30276508134 102605300449 102616944397

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8813
