import Joins.G61
import Direct300.Search

namespace Direct300.S6055
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21154178690 21157513698 70491287986 70502931935

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6055
