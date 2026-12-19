import Joins.G53
import Direct300.Search

namespace Direct300.S5271
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18531786718 18535141966 61362431653 61374075600

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5271
