import Joins.G79
import Direct300.Search

namespace Direct300.S7882
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27211044463 27214341631 91764783550 91776427500

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7882
