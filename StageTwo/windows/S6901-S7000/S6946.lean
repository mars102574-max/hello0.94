import Joins.G70
import Direct300.Search

namespace Direct300.S6946
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24116638750 24119953953 80866046906 80877690854

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6946
