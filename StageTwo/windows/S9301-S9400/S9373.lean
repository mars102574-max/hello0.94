import Joins.G94
import Direct300.Search

namespace Direct300.S9373
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32108368363 32111641123 109125912115 109137556065

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9373
