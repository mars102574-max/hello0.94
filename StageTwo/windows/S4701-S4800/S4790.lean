import Joins.G48
import Direct300.Search

namespace Direct300.S4790
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16914570599 16917939956 55761691987 55773335937

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4790
